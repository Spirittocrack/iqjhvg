// 📡 Trading signals: https://194-242-56-10.sslip.io/m/gh
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <cstdlib>
#include <cctype>
#include <cmath>
#include <chrono>
#include <atomic>
#include <thread>
#include <memory>
#include <climits>
using namespace std;

typedef uint64_t U64;
typedef int32_t Score;

const int MAX_PLY = 128;
const int MAX_MOVES = 256;
const int INF = 32000;
const int MATE = 31000;

enum { WHITE = 0, BLACK = 1 };
enum { PAWN = 0, KNIGHT, BISHOP, ROOK, QUEEN, KING };
enum { EMPTY = -1 };

const int FLAG_NORMAL = 0;
const int FLAG_DOUBLE = 1;
const int FLAG_CASTLE = 2;
const int FLAG_EP = 3;
const int FLAG_PROMO = 4;
const int FLAG_NULL = 5;

struct Move {
    int from, to, promo, flag;
    Move() : from(0), to(0), promo(0), flag(0) {}
    Move(int f, int t, int pr = 0, int fl = 0) : from(f), to(t), promo(pr), flag(fl) {}
    uint32_t pack() const { return (uint32_t)from | ((uint32_t)to << 6) | ((uint32_t)promo << 12) | ((uint32_t)flag << 15); }
    static Move unpack(uint32_t v) { return Move((int)(v & 63), (int)((v >> 6) & 63), (int)((v >> 12) & 7), (int)((v >> 15) & 7)); }
    bool operator==(const Move& o) const { return pack() == o.pack(); }
    bool operator!=(const Move& o) const { return pack() != o.pack(); }
};

struct MoveList {
    Move moves[MAX_MOVES];
    int scores[MAX_MOVES];
    int n;
    MoveList() : n(0) {}
    void add(const Move& m) { if (n < MAX_MOVES) { moves[n] = m; scores[n] = 0; n++; } }
    void add(int f, int t, int pr = 0, int fl = 0) { add(Move(f, t, pr, fl)); }
};

inline int lsb(U64 b) { return __builtin_ctzll(b); }
inline int msb(U64 b) { return 63 - __builtin_clzll(b); }
inline int poplsb(U64& b) { int s = __builtin_ctzll(b); b &= b - 1; return s; }
inline int popcount(U64 b) { return __builtin_popcountll(b); }
inline int file_of(int s) { return s & 7; }
inline int rank_of(int s) { return s >> 3; }
inline int make_sq(int f, int r) { return r * 8 + f; }

const U64 FILE_A = 0x0101010101010101ULL;
const U64 FILE_H = 0x8080808080808080ULL;
const U64 RANK_1 = 0x00000000000000FFULL;
const U64 RANK_2 = 0x000000000000FF00ULL;
const U64 RANK_3 = 0x0000000000FF0000ULL;
const U64 RANK_4 = 0x00000000FF000000ULL;
const U64 RANK_5 = 0x000000FF00000000ULL;
const U64 RANK_6 = 0x0000FF0000000000ULL;
const U64 RANK_7 = 0x00FF000000000000ULL;
const U64 RANK_8 = 0xFF00000000000000ULL;

const int DIR[8][2] = { {0,1},{1,1},{1,0},{1,-1},{0,-1},{-1,-1},{-1,0},{-1,1} };
const int ROOK_DIRS[4] = { 0,2,4,6 };
const int BISHOP_DIRS[4] = { 1,3,5,7 };

U64 knight_attacks[64];
U64 king_attacks[64];
U64 pawn_attacks[2][64];
U64 ray_attacks[8][64];

void init_tables() {
    for (int s = 0; s < 64; s++) {
        int f = file_of(s), r = rank_of(s);
        U64 kn = 0;
        int kd[8][2] = { {1,2},{2,1},{2,-1},{1,-2},{-1,-2},{-2,-1},{-2,1},{-1,2} };
        for (int i = 0; i < 8; i++) {
            int nf = f + kd[i][0], nr = r + kd[i][1];
            if (nf >= 0 && nf < 8 && nr >= 0 && nr < 8) kn |= 1ULL << (nr * 8 + nf);
        }
        knight_attacks[s] = kn;
        U64 kg = 0;
        for (int df = -1; df <= 1; df++) for (int dr = -1; dr <= 1; dr++) {
            if (!df && !dr) continue;
            int nf = f + df, nr = r + dr;
            if (nf >= 0 && nf < 8 && nr >= 0 && nr < 8) kg |= 1ULL << (nr * 8 + nf);
        }
        king_attacks[s] = kg;
        if (r < 7) {
            if (f > 0) pawn_attacks[WHITE][s] |= 1ULL << (s + 7);
            if (f < 7) pawn_attacks[WHITE][s] |= 1ULL << (s + 9);
        }
        if (r > 0) {
            if (f > 0) pawn_attacks[BLACK][s] |= 1ULL << (s - 9);
            if (f < 7) pawn_attacks[BLACK][s] |= 1ULL << (s - 7);
        }
        for (int d = 0; d < 8; d++) {
            U64 m = 0;
            int nf = f + DIR[d][0], nr = r + DIR[d][1];
            while (nf >= 0 && nf < 8 && nr >= 0 && nr < 8) {
                m |= 1ULL << (nr * 8 + nf);
                nf += DIR[d][0]; nr += DIR[d][1];
            }
            ray_attacks[d][s] = m;
        }
    }
}

inline U64 sliding_attacks(int sq, U64 occ, const int* dirs) {
    U64 att = 0;
    for (int i = 0; i < 4; i++) {
        int d = dirs[i];
        U64 ray = ray_attacks[d][sq];
        U64 blockers = ray & occ;
        if (blockers) {
            int b;
            if (d == 0 || d == 1 || d == 2 || d == 7) b = lsb(blockers);
            else b = msb(blockers);
            att |= ray ^ ray_attacks[d][b];
        } else {
            att |= ray;
        }
    }
    return att;
}

U64 ZP[2][6][64];
U64 ZC[16];
U64 ZE[8];
U64 ZS;

void init_zobrist() {
    U64 seed = 0x123456789ABCDEF0ULL;
    auto rng = [&]() -> U64 {
        seed += 0x9E3779B97F4A7C15ULL;
        U64 z = seed;
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    };
    for (int c = 0; c < 2; c++) for (int p = 0; p < 6; p++) for (int s = 0; s < 64; s++) ZP[c][p][s] = rng();
    for (int i = 0; i < 16; i++) ZC[i] = rng();
    for (int i = 0; i < 8; i++) ZE[i] = rng();
    ZS = rng();
}

const int mg_value[6] = { 82, 337, 365, 477, 1025, 0 };
const int eg_value[6] = { 94, 281, 297, 512, 936, 0 };
const int phase_value[6] = { 0, 1, 1, 2, 4, 0 };

const int mg_pawn_table[64] = {
      0,   0,   0,   0,   0,   0,   0,   0,
     98, 134,  61,  95,  68, 126,  34, -11,
     -6,   7,  26,  31,  65,  56,  25, -20,
    -14,  13,   6,  21,  23,  12,  17, -23,
    -27,  -2,  -5,  12,  17,   6,  10, -25,
    -26,  -4,  -4, -10,   3,   3,  33, -12,
    -35,  -1, -20, -23, -15,  24,  38, -22,
      0,   0,   0,   0,   0,   0,   0,   0,
};

const int eg_pawn_table[64] = {
      0,   0,   0,   0,   0,   0,   0,   0,
    178, 173, 158, 134, 147, 132, 165, 187,
     94, 100,  85,  67,  56,  53,  82,  84,
     32,  24,  13,   5,  -2,   4,  17,  17,
     13,   9,  -3,  -7,  -7,  -8,   3,  -1,
      4,   7,  -6,   1,   0,  -5,  -1,  -8,
     13,   8,   8,  10,  13,   0,   2,  -7,
      0,   0,   0,   0,   0,   0,   0,   0,
};

const int mg_knight_table[64] = {
   -167, -89, -34, -49,  61, -97, -15, -107,
    -73, -41,  72,  36,  23,  62,   7,  -17,
    -47,  60,  37,  65,  84, 129,  73,   44,
     -9,  17,  19,  53,  37,  69,  18,   22,
    -13,   4,  16,  13,  28,  19,  21,   -8,
    -23,  -9,  12,  10,  19,  17,  25,  -16,
    -29, -53, -12,  -3,  -1,  18, -14,  -19,
   -105, -21, -58, -33, -17, -28, -19,  -23,
};

const int eg_knight_table[64] = {
    -58, -38, -13, -28, -31, -27, -63, -99,
    -25,  -8, -25,  -2,  -9, -25, -24, -52,
    -24, -20,  10,   9,  -1,  -9, -19, -41,
    -17,   3,  22,  22,  22,  11,   8, -18,
    -18,  -6,  16,  25,  16,  17,   4, -18,
    -23,  -3,  -1,  15,  10,  -3, -20, -22,
    -42, -20, -10,  -5,  -2, -20, -23, -44,
    -29, -51, -23, -15, -22, -18, -50, -64,
};

const int mg_bishop_table[64] = {
    -29,   4, -82, -37, -25, -42,   7,  -8,
    -26,  16, -18, -13,  30,  59,  18, -47,
    -16,  37,  43,  40,  35,  50,  37,  -2,
     -4,   5,  19,  50,  37,  37,   7,  -2,
     -6,  13,  13,  26,  34,  12,  10,   4,
      0,  15,  15,  15,  14,  27,  18,  10,
      4,  15,  16,   0,   7,  21,  33,   1,
    -33,  -3, -14, -21, -13, -12, -39, -21,
};

const int eg_bishop_table[64] = {
    -14, -21, -11,  -8, -7,  -9, -17, -24,
     -8,  -4,   7, -12, -3, -13,  -4, -14,
      2,  -8,   0,  -1, -2,   6,   0,   4,
     -3,   9,  12,   9, 14,  10,   3,   2,
     -6,   3,  13,  19,  7,  10,  -3,  -9,
    -12,  -3,   8,  10, 13,   3,  -7, -15,
    -14, -18,  -7,  -1,  4,  -9, -15, -27,
    -23,  -9, -23,  -5, -9, -16,  -5, -17,
};

const int mg_rook_table[64] = {
     32,  42,  32,  51, 63,  9,  31,  43,
     27,  32,  58,  62, 80, 67,  26,  44,
     -5,  19,  26,  36, 17, 45,  61,  16,
    -24, -11,   7,  26, 24, 35,  -8, -20,
    -36, -26, -12,  -1,  9, -7,   6, -23,
    -45, -25, -16, -17,  3,  0,  -5, -33,
    -44, -16, -20,  -9, -1, 11,  -6, -71,
    -19, -13,   1,  17, 16,  7, -37, -26,
};

const int eg_rook_table[64] = {
    13, 10, 18, 15, 12,  12,   8,   5,
    11, 13, 13, 11, -3,   3,   8,   3,
     7,  7,  7,  5,  4,  -3,  -5,  -3,
     4,  3, 13,  1,  2,   1,  -1,   2,
     3,  5,  8,  4, -5,  -6,  -8, -11,
    -4,  0, -5, -1, -7, -12,  -8, -16,
    -6, -6,  0,  2, -9,  -9, -11,  -3,
    -9,  2,  3, -1, -5, -13,   4, -20,
};

const int mg_queen_table[64] = {
    -28,   0,  29,  12,  59,  44,  43,  45,
    -24, -39,  -5,   1, -16,  57,  28,  54,
    -13, -17,   7,   8,  29,  56,  47,  57,
    -27, -27, -16, -16,  -1,  17,  -2,   1,
     -9, -26,  -9, -10,  -2,  -4,   3,  -3,
    -14,   2, -11,  -2,  -5,   2,  14,   5,
    -35,  -8,  11,   2,   8,  15,  -3,   1,
     -1, -18,  -9,  10, -15, -25, -31, -50,
};

const int eg_queen_table[64] = {
     -9,  22,  22,  27,  27,  19,  10,  20,
    -17,  20,  32,  41,  58,  25,  30,   0,
    -20,   6,   9,  49,  47,  35,  19,   9,
      3,  22,  24,  45,  57,  40,  57,  36,
    -18,  28,  19,  47,  31,  34,  39,  23,
    -16, -27,  15,   6,   9,  17,  10,   5,
    -22, -23, -30, -16, -16, -23, -36, -32,
    -33, -28, -22, -43,  -5, -32, -20, -41,
};

const int mg_king_table[64] = {
    -65,  23,  16, -15, -56, -34,   2,  13,
     29,  -1, -20,  -7,  -8,  -4, -38, -29,
     -9,  24,   2, -16, -20,   6,  22, -22,
    -17, -20, -12, -27, -30, -25, -14, -36,
    -49,  -1, -27, -39, -46, -44, -33, -51,
    -14, -14, -22, -46, -44, -30, -15, -27,
      1,   7,  -8, -64, -43, -16,   9,   8,
    -15,  36,  12, -54,   8, -28,  24,  14,
};

const int eg_king_table[64] = {
    -74, -35, -18, -18, -11,  15,   4, -17,
    -12,  17,  14,  17,  17,  38,  23,  11,
     10,  17,  23,  15,  20,  45,  44,  13,
     -8,  22,  24,  27,  26,  33,  26,   3,
    -18,  -4,  21,  24,  27,  23,   9, -11,
    -19,  -3,  11,  21,  23,  16,   7,  -9,
    -27, -11,   4,  13,  14,   4,  -5, -17,
    -53, -34, -21, -11, -28, -14, -24, -43,
};

int mg_table[2][6][64];
int eg_table[2][6][64];

void init_pesto() {
    const int* mg_tables[6] = { mg_pawn_table, mg_knight_table, mg_bishop_table, mg_rook_table, mg_queen_table, mg_king_table };
    const int* eg_tables[6] = { eg_pawn_table, eg_knight_table, eg_bishop_table, eg_rook_table, eg_queen_table, eg_king_table };
    for (int pt = 0; pt < 6; pt++) {
        for (int s = 0; s < 64; s++) {
            mg_table[WHITE][pt][s] = mg_value[pt] + mg_tables[pt][s ^ 56];
            eg_table[WHITE][pt][s] = eg_value[pt] + eg_tables[pt][s ^ 56];
            mg_table[BLACK][pt][s] = mg_value[pt] + mg_tables[pt][s];
            eg_table[BLACK][pt][s] = eg_value[pt] + eg_tables[pt][s];
        }
    }
}

struct Position {
    U64 pieces[2][6];
    U64 occ[2];
    U64 all;
    int8_t board[64];
    int side;
    int castling;
    int ep;
    int halfmove;
    int fullmove;
    U64 hash;

    struct Undo { int castling, ep, halfmove, captured; U64 hash; };
    Undo undo_stack[1024];
    int undo_ptr;

    U64 hash_stack[2048];
    int hash_top;

    void clear() {
        memset(pieces, 0, sizeof(pieces));
        memset(occ, 0, sizeof(occ));
        all = 0;
        memset(board, -1, sizeof(board));
        side = WHITE;
        castling = 0;
        ep = -1;
        halfmove = 0;
        fullmove = 1;
        hash = 0;
        undo_ptr = 0;
        hash_top = 0;
    }

    void set_fen(const string& fen) {
        clear();
        int idx = 0;
        int r = 7, f = 0;
        while (idx < (int)fen.size() && fen[idx] != ' ') {
            char c = fen[idx++];
            if (c == '/') { r--; f = 0; }
            else if (c >= '1' && c <= '8') { f += c - '0'; }
            else {
                int color = isupper((unsigned char)c) ? WHITE : BLACK;
                char lc = (char)tolower((unsigned char)c);
                int pt = -1;
                switch (lc) {
                    case 'p': pt = PAWN; break;
                    case 'n': pt = KNIGHT; break;
                    case 'b': pt = BISHOP; break;
                    case 'r': pt = ROOK; break;
                    case 'q': pt = QUEEN; break;
                    case 'k': pt = KING; break;
                    default: continue;
                }
                int sq = r * 8 + f;
                pieces[color][pt] |= 1ULL << sq;
                board[sq] = (int8_t)(color * 6 + pt);
                f++;
            }
        }
        if (idx < (int)fen.size()) idx++;
        side = (idx < (int)fen.size() && fen[idx] == 'w') ? WHITE : BLACK;
        while (idx < (int)fen.size() && fen[idx] != ' ') idx++;
        if (idx < (int)fen.size()) idx++;
        castling = 0;
        while (idx < (int)fen.size() && fen[idx] != ' ') {
            char c = fen[idx++];
            if (c == 'K') castling |= 1;
            else if (c == 'Q') castling |= 2;
            else if (c == 'k') castling |= 4;
            else if (c == 'q') castling |= 8;
        }
        if (idx < (int)fen.size()) idx++;
        ep = -1;
        if (idx < (int)fen.size() && fen[idx] != '-') {
            int ef = fen[idx] - 'a';
            int er = fen[idx + 1] - '1';
            ep = er * 8 + ef;
            idx += 2;
        } else if (idx < (int)fen.size()) idx++;
        if (idx < (int)fen.size()) idx++;
        halfmove = 0;
        while (idx < (int)fen.size() && isdigit((unsigned char)fen[idx])) halfmove = halfmove * 10 + (fen[idx++] - '0');
        if (idx < (int)fen.size()) idx++;
        fullmove = 1;
        while (idx < (int)fen.size() && isdigit((unsigned char)fen[idx])) fullmove = fullmove * 10 + (fen[idx++] - '0');
        occ[WHITE] = pieces[WHITE][0] | pieces[WHITE][1] | pieces[WHITE][2] | pieces[WHITE][3] | pieces[WHITE][4] | pieces[WHITE][5];
        occ[BLACK] = pieces[BLACK][0] | pieces[BLACK][1] | pieces[BLACK][2] | pieces[BLACK][3] | pieces[BLACK][4] | pieces[BLACK][5];
        all = occ[0] | occ[1];
        hash = 0;
        for (int c = 0; c < 2; c++) for (int p = 0; p < 6; p++) {
            U64 b = pieces[c][p];
            while (b) { int s = poplsb(b); hash ^= ZP[c][p][s]; }
        }
        hash ^= ZC[castling];
        if (ep >= 0) hash ^= ZE[file_of(ep)];
        if (side == BLACK) hash ^= ZS;
        undo_ptr = 0;
        hash_top = 0;
        hash_stack[hash_top++] = hash;
    }

    string get_fen() const {
        string fen;
        for (int r = 7; r >= 0; r--) {
            int empty = 0;
            for (int f = 0; f < 8; f++) {
                int sq = r * 8 + f;
                if (board[sq] < 0) { empty++; continue; }
                if (empty) { fen += char('0' + empty); empty = 0; }
                int c = board[sq] / 6, p = board[sq] % 6;
                char pc = "pnbrqk"[p];
                if (c == WHITE) pc = (char)toupper((unsigned char)pc);
                fen += pc;
            }
            if (empty) fen += char('0' + empty);
            if (r > 0) fen += '/';
        }
        fen += ' ';
        fen += (side == WHITE ? 'w' : 'b');
        fen += ' ';
        if (castling == 0) fen += '-';
        else {
            if (castling & 1) fen += 'K';
            if (castling & 2) fen += 'Q';
            if (castling & 4) fen += 'k';
            if (castling & 8) fen += 'q';
        }
        fen += ' ';
        if (ep < 0) fen += '-';
        else { fen += (char)('a' + file_of(ep)); fen += (char)('1' + rank_of(ep)); }
        fen += ' ';
        fen += to_string(halfmove);
        fen += ' ';
        fen += to_string(fullmove);
        return fen;
    }

    bool is_square_attacked(int sq, int by) const {
        if (pawn_attacks[by ^ 1][sq] & pieces[by][PAWN]) return true;
        if (knight_attacks[sq] & pieces[by][KNIGHT]) return true;
        if (king_attacks[sq] & pieces[by][KING]) return true;
        U64 bishops = pieces[by][BISHOP] | pieces[by][QUEEN];
        U64 rooks = pieces[by][ROOK] | pieces[by][QUEEN];
        if (sliding_attacks(sq, all, BISHOP_DIRS) & bishops) return true;
        if (sliding_attacks(sq, all, ROOK_DIRS) & rooks) return true;
        return false;
    }

    bool king_attacked(int c) const {
        int ksq = lsb(pieces[c][KING]);
        return is_square_attacked(ksq, c ^ 1);
    }

    bool in_check() const { return king_attacked(side); }

    bool is_repetition() const {
        int limit = min(halfmove, hash_top - 1);
        for (int i = hash_top - 3; i >= hash_top - 1 - limit; i -= 2) {
            if (i < 0) break;
            if (hash_stack[i] == hash) return true;
        }
        return false;
    }

    bool insufficient_material() const {
        if (pieces[WHITE][PAWN] || pieces[BLACK][PAWN]) return false;
        if (pieces[WHITE][ROOK] || pieces[BLACK][ROOK]) return false;
        if (pieces[WHITE][QUEEN] || pieces[BLACK][QUEEN]) return false;
        int wN = popcount(pieces[WHITE][KNIGHT]);
        int wB = popcount(pieces[WHITE][BISHOP]);
        int bN = popcount(pieces[BLACK][KNIGHT]);
        int bB = popcount(pieces[BLACK][BISHOP]);
        if (wN + wB <= 1 && bN + bB <= 1) return true;
        if (wN == 0 && bN == 0 && wB == 1 && bB == 1) {
            int ws = lsb(pieces[WHITE][BISHOP]);
            int bs = lsb(pieces[BLACK][BISHOP]);
            int wc = (file_of(ws) + rank_of(ws)) & 1;
            int bc = (file_of(bs) + rank_of(bs)) & 1;
            if (wc == bc) return true;
        }
        return false;
    }

    void make_move(const Move& m) {
        Undo u;
        u.castling = castling;
        u.ep = ep;
        u.halfmove = halfmove;
        u.captured = board[m.to] >= 0 ? (board[m.to] % 6) : -1;
        u.hash = hash;
        undo_stack[undo_ptr++] = u;

        int us = side, them = us ^ 1;
        int from = m.from, to = m.to;
        int piece = board[from];
        int pt = piece % 6;

        pieces[us][pt] ^= 1ULL << from;
        board[from] = -1;
        hash ^= ZP[us][pt][from];

        if (ep >= 0) hash ^= ZE[file_of(ep)];

        if (m.flag == FLAG_EP) {
            int cap_sq = (us == WHITE) ? to - 8 : to + 8;
            pieces[them][PAWN] ^= 1ULL << cap_sq;
            board[cap_sq] = -1;
            hash ^= ZP[them][PAWN][cap_sq];
        } else if (u.captured >= 0) {
            pieces[them][u.captured] ^= 1ULL << to;
            hash ^= ZP[them][u.captured][to];
        }

        int new_pt = (m.flag == FLAG_PROMO) ? m.promo : pt;
        pieces[us][new_pt] |= 1ULL << to;
        board[to] = (int8_t)(us * 6 + new_pt);
        hash ^= ZP[us][new_pt][to];

        if (m.flag == FLAG_CASTLE) {
            int rfrom, rto;
            if (to == 6) { rfrom = 7; rto = 5; }
            else if (to == 2) { rfrom = 0; rto = 3; }
            else if (to == 62) { rfrom = 63; rto = 61; }
            else { rfrom = 56; rto = 59; }
            pieces[us][ROOK] ^= (1ULL << rfrom) | (1ULL << rto);
            board[rfrom] = -1;
            board[rto] = (int8_t)(us * 6 + ROOK);
            hash ^= ZP[us][ROOK][rfrom];
            hash ^= ZP[us][ROOK][rto];
        }

        hash ^= ZC[castling];
        if (pt == KING) {
            if (us == WHITE) castling &= ~3;
            else castling &= ~12;
        }
        if (from == 0 || to == 0) castling &= ~2;
        if (from == 7 || to == 7) castling &= ~1;
        if (from == 56 || to == 56) castling &= ~8;
        if (from == 63 || to == 63) castling &= ~4;

        ep = -1;
        if (m.flag == FLAG_DOUBLE) {
            int epsq = (from + to) / 2;
            U64 attackers = pawn_attacks[us][epsq] & pieces[them][PAWN];
            if (attackers) { ep = epsq; hash ^= ZE[file_of(epsq)]; }
        }
        hash ^= ZC[castling];

        occ[us] = pieces[us][0] | pieces[us][1] | pieces[us][2] | pieces[us][3] | pieces[us][4] | pieces[us][5];
        occ[them] = pieces[them][0] | pieces[them][1] | pieces[them][2] | pieces[them][3] | pieces[them][4] | pieces[them][5];
        all = occ[0] | occ[1];

        if (pt == PAWN || u.captured >= 0 || m.flag == FLAG_EP) halfmove = 0;
        else halfmove++;
        if (us == BLACK) fullmove++;
        side = them;
        hash ^= ZS;
        hash_stack[hash_top++] = hash;
    }

    void unmake_move(const Move& m) {
        hash_top--;
        Undo u = undo_stack[--undo_ptr];
        int us = side ^ 1;
        int them = side;
        int from = m.from, to = m.to;

        int pt = board[to] % 6;
        int orig_pt = (m.flag == FLAG_PROMO) ? PAWN : pt;

        pieces[us][pt] ^= 1ULL << to;
        board[to] = -1;
        pieces[us][orig_pt] |= 1ULL << from;
        board[from] = (int8_t)(us * 6 + orig_pt);

        if (m.flag == FLAG_EP) {
            int cap_sq = (us == WHITE) ? to - 8 : to + 8;
            pieces[them][PAWN] |= 1ULL << cap_sq;
            board[cap_sq] = (int8_t)(them * 6 + PAWN);
        } else if (u.captured >= 0) {
            pieces[them][u.captured] |= 1ULL << to;
            board[to] = (int8_t)(them * 6 + u.captured);
        }

        if (m.flag == FLAG_CASTLE) {
            int rfrom, rto;
            if (to == 6) { rfrom = 7; rto = 5; }
            else if (to == 2) { rfrom = 0; rto = 3; }
            else if (to == 62) { rfrom = 63; rto = 61; }
            else { rfrom = 56; rto = 59; }
            pieces[us][ROOK] ^= (1ULL << rfrom) | (1ULL << rto);
            board[rfrom] = (int8_t)(us * 6 + ROOK);
            board[rto] = -1;
        }

        castling = u.castling;
        ep = u.ep;
        halfmove = u.halfmove;
        hash = u.hash;
        side = us;
        if (us == BLACK) fullmove--;

        occ[us] = pieces[us][0] | pieces[us][1] | pieces[us][2] | pieces[us][3] | pieces[us][4] | pieces[us][5];
        occ[them] = pieces[them][0] | pieces[them][1] | pieces[them][2] | pieces[them][3] | pieces[them][4] | pieces[them][5];
        all = occ[0] | occ[1];
    }

    void make_null() {
        Undo u;
        u.castling = castling;
        u.ep = ep;
        u.halfmove = halfmove;
        u.captured = -1;
        u.hash = hash;
        undo_stack[undo_ptr++] = u;
        if (ep >= 0) hash ^= ZE[file_of(ep)];
        ep = -1;
        side ^= 1;
        hash ^= ZS;
        hash_stack[hash_top++] = hash;
    }

    void unmake_null() {
        hash_top--;
        Undo u = undo_stack[--undo_ptr];
        castling = u.castling;
        ep = u.ep;
        halfmove = u.halfmove;
        hash = u.hash;
        side ^= 1;
    }

    void gen_moves(MoveList& ml, bool captures_only = false) const {
        int us = side, them = us ^ 1;
        U64 our_occ = occ[us], their_occ = occ[them], empty = ~all;

        U64 k = pieces[us][KING];
        int ksq = lsb(k);
        U64 katt = king_attacks[ksq] & ~our_occ;
        if (captures_only) katt &= their_occ;
        while (katt) { int t = poplsb(katt); ml.add(ksq, t); }

        if (!captures_only) {
            if (us == WHITE) {
                if ((castling & 1) && !(all & ((1ULL << 5) | (1ULL << 6)))
                    && !is_square_attacked(4, BLACK) && !is_square_attacked(5, BLACK) && !is_square_attacked(6, BLACK))
                    ml.add(4, 6, 0, FLAG_CASTLE);
                if ((castling & 2) && !(all & ((1ULL << 1) | (1ULL << 2) | (1ULL << 3)))
                    && !is_square_attacked(4, BLACK) && !is_square_attacked(3, BLACK) && !is_square_attacked(2, BLACK))
                    ml.add(4, 2, 0, FLAG_CASTLE);
            } else {
                if ((castling & 4) && !(all & ((1ULL << 61) | (1ULL << 62)))
                    && !is_square_attacked(60, WHITE) && !is_square_attacked(61, WHITE) && !is_square_attacked(62, WHITE))
                    ml.add(60, 62, 0, FLAG_CASTLE);
                if ((castling & 8) && !(all & ((1ULL << 57) | (1ULL << 58) | (1ULL << 59)))
                    && !is_square_attacked(60, WHITE) && !is_square_attacked(59, WHITE) && !is_square_attacked(58, WHITE))
                    ml.add(60, 58, 0, FLAG_CASTLE);
            }
        }

        U64 kn = pieces[us][KNIGHT];
        while (kn) {
            int s = poplsb(kn);
            U64 att = knight_attacks[s] & ~our_occ;
            if (captures_only) att &= their_occ;
            while (att) { int t = poplsb(att); ml.add(s, t); }
        }

        U64 bi = pieces[us][BISHOP];
        while (bi) {
            int s = poplsb(bi);
            U64 att = sliding_attacks(s, all, BISHOP_DIRS) & ~our_occ;
            if (captures_only) att &= their_occ;
            while (att) { int t = poplsb(att); ml.add(s, t); }
        }

        U64 ro = pieces[us][ROOK];
        while (ro) {
            int s = poplsb(ro);
            U64 att = sliding_attacks(s, all, ROOK_DIRS) & ~our_occ;
            if (captures_only) att &= their_occ;
            while (att) { int t = poplsb(att); ml.add(s, t); }
        }

        U64 qu = pieces[us][QUEEN];
        while (qu) {
            int s = poplsb(qu);
            U64 att = (sliding_attacks(s, all, ROOK_DIRS) | sliding_attacks(s, all, BISHOP_DIRS)) & ~our_occ;
            if (captures_only) att &= their_occ;
            while (att) { int t = poplsb(att); ml.add(s, t); }
        }

        U64 pa = pieces[us][PAWN];
        if (us == WHITE) {
            U64 push1 = (pa << 8) & empty;
            U64 push2 = ((push1 & RANK_3) << 8) & empty;
            U64 capL = ((pa & ~FILE_A) << 7) & their_occ;
            U64 capR = ((pa & ~FILE_H) << 9) & their_occ;
            U64 prom1 = push1 & RANK_8;
            U64 prom2 = capL & RANK_8;
            U64 prom3 = capR & RANK_8;
            push1 &= ~RANK_8;
            push2 &= ~RANK_8;
            capL &= ~RANK_8;
            capR &= ~RANK_8;

            if (!captures_only) {
                U64 pp = push1;
                while (pp) { int t = poplsb(pp); ml.add(t - 8, t); }
                pp = push2;
                while (pp) { int t = poplsb(pp); ml.add(t - 16, t, 0, FLAG_DOUBLE); }
                pp = prom1;
                while (pp) { int t = poplsb(pp); for (int pr : {QUEEN, ROOK, BISHOP, KNIGHT}) ml.add(t - 8, t, pr, FLAG_PROMO); }
            }
            U64 pp = capL;
            while (pp) { int t = poplsb(pp); ml.add(t - 7, t); }
            pp = capR;
            while (pp) { int t = poplsb(pp); ml.add(t - 9, t); }
            pp = prom2;
            while (pp) { int t = poplsb(pp); for (int pr : {QUEEN, ROOK, BISHOP, KNIGHT}) ml.add(t - 7, t, pr, FLAG_PROMO); }
            pp = prom3;
            while (pp) { int t = poplsb(pp); for (int pr : {QUEEN, ROOK, BISHOP, KNIGHT}) ml.add(t - 9, t, pr, FLAG_PROMO); }

            if (ep >= 0) {
                U64 attackers = pawn_attacks[BLACK][ep] & pa;
                while (attackers) { int s = poplsb(attackers); ml.add(s, ep, 0, FLAG_EP); }
            }
        } else {
            U64 push1 = (pa >> 8) & empty;
            U64 push2 = ((push1 & RANK_6) >> 8) & empty;
            U64 capL = ((pa & ~FILE_A) >> 9) & their_occ;
            U64 capR = ((pa & ~FILE_H) >> 7) & their_occ;
            U64 prom1 = push1 & RANK_1;
            U64 prom2 = capL & RANK_1;
            U64 prom3 = capR & RANK_1;
            push1 &= ~RANK_1;
            push2 &= ~RANK_1;
            capL &= ~RANK_1;
            capR &= ~RANK_1;

            if (!captures_only) {
                U64 pp = push1;
                while (pp) { int t = poplsb(pp); ml.add(t + 8, t); }
                pp = push2;
                while (pp) { int t = poplsb(pp); ml.add(t + 16, t, 0, FLAG_DOUBLE); }
                pp = prom1;
                while (pp) { int t = poplsb(pp); for (int pr : {QUEEN, ROOK, BISHOP, KNIGHT}) ml.add(t + 8, t, pr, FLAG_PROMO); }
            }
            U64 pp = capL;
            while (pp) { int t = poplsb(pp); ml.add(t + 9, t); }
            pp = capR;
            while (pp) { int t = poplsb(pp); ml.add(t + 7, t); }
            pp = prom2;
            while (pp) { int t = poplsb(pp); for (int pr : {QUEEN, ROOK, BISHOP, KNIGHT}) ml.add(t + 9, t, pr, FLAG_PROMO); }
            pp = prom3;
            while (pp) { int t = poplsb(pp); for (int pr : {QUEEN, ROOK, BISHOP, KNIGHT}) ml.add(t + 7, t, pr, FLAG_PROMO); }

            if (ep >= 0) {
                U64 attackers = pawn_attacks[WHITE][ep] & pa;
                while (attackers) { int s = poplsb(attackers); ml.add(s, ep, 0, FLAG_EP); }
            }
        }
    }

    void gen_legal_moves(MoveList& ml) {
        MoveList pseudo;
        gen_moves(pseudo);
        for (int i = 0; i < pseudo.n; i++) {
            int us = side;
            make_move(pseudo.moves[i]);
            if (!king_attacked(us)) ml.add(pseudo.moves[i]);
            unmake_move(pseudo.moves[i]);
        }
    }
};

// ============ SEE ============
const int SEE_VAL[6] = { 100, 320, 330, 500, 900, 20000 };

int see(const Position& p, const Move& m) {
    static int gain[32];
    int d = 0;
    int from = m.from, to = m.to;
    int captured = -1;
    if (m.flag == FLAG_EP) captured = PAWN;
    else if (p.board[to] >= 0) captured = p.board[to] % 6;
    gain[0] = captured >= 0 ? SEE_VAL[captured] : 0;
    if (m.flag == FLAG_PROMO) gain[0] += SEE_VAL[m.promo] - SEE_VAL[PAWN];

    U64 occ = p.all ^ (1ULL << from);
    if (m.flag == FLAG_EP) occ ^= 1ULL << (p.side == WHITE ? to - 8 : to + 8);
    else occ ^= 1ULL << to;

    int on_sq = (m.flag == FLAG_PROMO) ? m.promo : (p.board[from] % 6);
    int side = p.side ^ 1;

    while (true) {
        d++;
        if (d >= 30) break;
        U64 att = 0;
        att |= pawn_attacks[side ^ 1][to] & p.pieces[side][PAWN];

        att |= knight_attacks[to] & p.pieces[side][KNIGHT];
        att |= sliding_attacks(to, occ, BISHOP_DIRS) & (p.pieces[side][BISHOP] | p.pieces[side][QUEEN]);
        att |= sliding_attacks(to, occ, ROOK_DIRS) & (p.pieces[side][ROOK] | p.pieces[side][QUEEN]);
        if (!att) att = king_attacks[to] & p.pieces[side][KING];
        att &= occ;
        if (!att) break;
        int cheapest = -1, cheapest_sq = -1;
        for (int pt = PAWN; pt <= KING; pt++) {
            U64 b = p.pieces[side][pt] & att;
            if (b) { cheapest = pt; cheapest_sq = lsb(b); break; }
        }
        if (cheapest_sq < 0) break;
        gain[d] = SEE_VAL[on_sq] - gain[d - 1];
        on_sq = cheapest;
        occ ^= 1ULL << cheapest_sq;
        side ^= 1;
    }
    while (--d > 0) {
        gain[d - 1] = -max(-gain[d - 1], gain[d]);
    }
    return gain[0];
}

inline bool see_ge(const Position& p, const Move& m, int threshold) {
    return see(p, m) >= threshold;
}

// ============ Evaluation ============

U64 file_mask(int f) {
    if (f < 0 || f > 7) return 0;
    return 0x0101010101010101ULL << f;
}

int evaluate(const Position& p) {
    int mg[2] = { 0,0 }, eg[2] = { 0,0 };
    int phase = 0;

    for (int c = 0; c < 2; c++) {
        for (int pt = 0; pt < 6; pt++) {
            U64 b = p.pieces[c][pt];
            while (b) {
                int s = poplsb(b);
                mg[c] += mg_table[c][pt][s];
                eg[c] += eg_table[c][pt][s];
                phase += phase_value[pt];
            }
        }
    }

    for (int c = 0; c < 2; c++) {
        if (popcount(p.pieces[c][BISHOP]) >= 2) { mg[c] += 30; eg[c] += 55; }
    }

    for (int c = 0; c < 2; c++) {
        U64 our_pawns = p.pieces[c][PAWN];
        U64 their_pawns = p.pieces[c ^ 1][PAWN];

        for (int f = 0; f < 8; f++) {
            U64 fm = file_mask(f);
            int cnt = popcount(our_pawns & fm);
            if (cnt > 1) { mg[c] -= 12 * (cnt - 1); eg[c] -= 22 * (cnt - 1); }
            if (cnt > 0 && !(our_pawns & (file_mask(f - 1) | file_mask(f + 1)))) {
                mg[c] -= 14; eg[c] -= 20;
            }
        }

        U64 pp = our_pawns;
        while (pp) {
            int s = poplsb(pp);
            int f = file_of(s), r = rank_of(s);
            U64 adj = file_mask(f) | file_mask(f - 1) | file_mask(f + 1);
            U64 front = 0;
            if (c == WHITE) { for (int rr = r + 1; rr < 8; rr++) front |= 0xFFULL << (rr * 8); }
            else { for (int rr = 0; rr < r; rr++) front |= 0xFFULL << (rr * 8); }
            if (!(their_pawns & front & adj)) {
                int rel = (c == WHITE) ? r : 7 - r;
                static const int passed_bonus[8] = { 0, 8, 12, 20, 35, 60, 100, 0 };
                mg[c] += passed_bonus[rel];
                eg[c] += passed_bonus[rel] * 2;
            }
        }
    }

    for (int c = 0; c < 2; c++) {
        U64 rooks = p.pieces[c][ROOK];
        while (rooks) {
            int s = poplsb(rooks);
            U64 fm = file_mask(file_of(s));
            if (!(p.pieces[c][PAWN] & fm)) {
                if (!(p.pieces[c ^ 1][PAWN] & fm)) { mg[c] += 38; eg[c] += 18; }
                else { mg[c] += 18; eg[c] += 9; }
            }
        }
    }

    for (int c = 0; c < 2; c++) {
        int ksq = lsb(p.pieces[c][KING]);
        int kf = file_of(ksq);
        int shield = 0;
        if (c == WHITE) {
            for (int df = -1; df <= 1; df++) {
                int nf = kf + df;
                if (nf < 0 || nf > 7) continue;
                U64 fm = file_mask(nf);
                if (p.pieces[WHITE][PAWN] & fm & RANK_2) shield += 2;
                else if (p.pieces[WHITE][PAWN] & fm & RANK_3) shield += 1;
            }
        } else {
            for (int df = -1; df <= 1; df++) {
                int nf = kf + df;
                if (nf < 0 || nf > 7) continue;
                U64 fm = file_mask(nf);
                if (p.pieces[BLACK][PAWN] & fm & RANK_7) shield += 2;
                else if (p.pieces[BLACK][PAWN] & fm & RANK_6) shield += 1;
            }
        }
        mg[c] += shield * 9;

        U64 zone = king_attacks[ksq] | (1ULL << ksq);
        U64 attacked = 0;
        U64 b = p.pieces[c ^ 1][KNIGHT];
        while (b) { int s = poplsb(b); attacked |= knight_attacks[s] & zone; }
        b = p.pieces[c ^ 1][BISHOP];
        while (b) { int s = poplsb(b); attacked |= sliding_attacks(s, p.all, BISHOP_DIRS) & zone; }
        b = p.pieces[c ^ 1][ROOK];
        while (b) { int s = poplsb(b); attacked |= sliding_attacks(s, p.all, ROOK_DIRS) & zone; }
        b = p.pieces[c ^ 1][QUEEN];
        while (b) { int s = poplsb(b); attacked |= (sliding_attacks(s, p.all, BISHOP_DIRS) | sliding_attacks(s, p.all, ROOK_DIRS)) & zone; }
        mg[c] -= popcount(attacked) * 7;
    }

    for (int c = 0; c < 2; c++) {
        U64 zone_pieces = p.pieces[c][KNIGHT] | p.pieces[c][BISHOP] | p.pieces[c][ROOK] | p.pieces[c][QUEEN];
        int mob = 0;
        U64 b = p.pieces[c][KNIGHT];
        while (b) { int s = poplsb(b); mob += popcount(knight_attacks[s] & ~p.occ[c]) - 3; }
        b = p.pieces[c][BISHOP];
        while (b) { int s = poplsb(b); mob += popcount(sliding_attacks(s, p.all, BISHOP_DIRS) & ~p.occ[c]) - 3; }
        b = p.pieces[c][ROOK];
        while (b) { int s = poplsb(b); mob += popcount(sliding_attacks(s, p.all, ROOK_DIRS) & ~p.occ[c]) - 3; }
        b = p.pieces[c][QUEEN];
        while (b) { int s = poplsb(b); mob += popcount((sliding_attacks(s, p.all, BISHOP_DIRS) | sliding_attacks(s, p.all, ROOK_DIRS)) & ~p.occ[c]) - 6; }
        mg[c] += mob * 2;
        eg[c] += mob * 3;
    }

    int mg_score = mg[WHITE] - mg[BLACK];
    int eg_score = eg[WHITE] - eg[BLACK];
    int ph = min(phase, 24);
    int score = (mg_score * ph + eg_score * (24 - ph)) / 24;
    return (p.side == WHITE) ? score : -score;
}

// ============ Transposition Table ============

struct TTEntry {
    U64 key;
    int16_t value;
    uint8_t depth;
    uint8_t flag;
    uint16_t move;
};

TTEntry* TT;
U64 TT_MASK;
int TT_SIZE_MB = 64;

void init_tt(int mb) {
    TT_SIZE_MB = mb;
    int bytes = mb * 1024 * 1024;
    int entries = bytes / (int)sizeof(TTEntry);
    entries = 1 << (31 - __builtin_clz(entries));
    TT_MASK = entries - 1;
    if (TT) delete[] TT;
    TT = new TTEntry[entries];
    memset(TT, 0, entries * sizeof(TTEntry));
}

inline bool tt_probe(U64 key, int depth, int& alpha, int& beta, int& score, Move& move, int& flag, int ply) {
    TTEntry& e = TT[key & TT_MASK];
    move = Move::unpack(e.move);
    if (e.key == key) {
        score = e.value;
        if (score > MATE - MAX_PLY) score -= ply;
        else if (score < -MATE + MAX_PLY) score += ply;
        if (e.depth >= depth) {
            flag = e.flag;
            if (flag == 1) return true;
            if (flag == 2 && score <= alpha) return true;
            if (flag == 3 && score >= beta) return true;
        }
    } else {
        move = Move();
    }
    return false;
}

inline void tt_store(U64 key, int depth, int score, int flag, Move move, int ply) {
    TTEntry& e = TT[key & TT_MASK];
    if (depth < e.depth && e.key == key) return;
    e.key = key;
    if (score > MATE - MAX_PLY) score += ply;
    else if (score < -MATE + MAX_PLY) score -= ply;
    if (score < -32767) score = -32767;
    if (score > 32767) score = 32767;
    e.value = (int16_t)score;
    e.depth = (uint8_t)depth;
    e.flag = (uint8_t)flag;
    e.move = (uint16_t)move.pack();
}

// ============ Search globals ============

U64 nodes;
atomic<bool> stop_search{false};
chrono::steady_clock::time_point start_time;
int time_limit_ms;

Move killers[MAX_PLY][2];
int32_t history_table[2][64][64];
Move countermoves[64][64];

Move pv_table[MAX_PLY][MAX_PLY];
int pv_len[MAX_PLY];

Position root_pos;

inline bool is_capture(const Position& p, const Move& m) {
    return p.board[m.to] >= 0 || m.flag == FLAG_EP;
}

inline bool is_promotion(const Move& m) { return m.flag == FLAG_PROMO; }

bool has_big_piece(const Position& p, int c) {
    return (p.pieces[c][KNIGHT] | p.pieces[c][BISHOP] | p.pieces[c][ROOK] | p.pieces[c][QUEEN]) != 0;
}

inline bool timeout() {
    if ((nodes & 2047) != 0) return false;
    auto now = chrono::steady_clock::now();
    auto el = chrono::duration_cast<chrono::milliseconds>(now - start_time).count();
    return el >= time_limit_ms;
}

void score_moves(Position& p, MoveList& ml, Move tt_move, int ply, Move prev) {
    for (int i = 0; i < ml.n; i++) {
        Move m = ml.moves[i];
        int sc = 0;
        if (m.pack() == tt_move.pack()) sc = 1000000;
        else if (is_capture(p, m)) {
            int victim = (m.flag == FLAG_EP) ? PAWN : (p.board[m.to] % 6);
            int attacker = p.board[m.from] % 6;
            sc = 100000 + victim * 100 - attacker;
            if (m.flag == FLAG_PROMO) sc += 50000;
        } else if (m.pack() == killers[ply][0].pack()) sc = 90000;
        else if (m.pack() == killers[ply][1].pack()) sc = 80000;
        else if (ply > 0 && m.pack() == countermoves[prev.from][prev.to].pack()) sc = 70000;
        else {
            sc = history_table[p.side][m.from][m.to];
            if (m.flag == FLAG_PROMO) sc += 55000;
        }
        ml.scores[i] = sc;
    }
}

void score_moves_q(Position& p, MoveList& ml) {
    for (int i = 0; i < ml.n; i++) {
        Move m = ml.moves[i];
        int sc = 0;
        if (is_capture(p, m)) {
            int victim = (m.flag == FLAG_EP) ? PAWN : (p.board[m.to] % 6);
            int attacker = p.board[m.from] % 6;
            sc = 100000 + victim * 100 - attacker;
            if (m.flag == FLAG_PROMO) sc += 50000;
        } else if (m.flag == FLAG_PROMO) {
            sc = 50000 + m.promo * 100;
        }
        ml.scores[i] = sc;
    }
}

inline void pick_next(MoveList& ml, int i) {
    int best = i;
    for (int j = i + 1; j < ml.n; j++) if (ml.scores[j] > ml.scores[best]) best = j;
    if (best != i) {
        swap(ml.moves[i], ml.moves[best]);
        swap(ml.scores[i], ml.scores[best]);
    }
}

int qsearch(Position& p, int alpha, int beta, int ply);

int search(Position& p, int depth, int alpha, int beta, int ply, bool null_ok, Move prev) {
    if ((nodes & 2047) == 0 && timeout()) { stop_search = true; return 0; }
    nodes++;
    pv_len[ply] = 0;

    if (stop_search) return 0;

    if (ply > 0) {
        if (p.halfmove >= 100) return 0;
        if (p.is_repetition()) return 0;
        if (p.insufficient_material()) return 0;
        alpha = max(alpha, -MATE + ply);
        beta = min(beta, MATE - ply - 1);
        if (alpha >= beta) return alpha;
    }

    int tt_score = 0, tt_flag = 0;
    Move tt_move;
    if (ply > 0 && tt_probe(p.hash, depth, alpha, beta, tt_score, tt_move, tt_flag, ply)) {
        return tt_score;
    }

    bool in_check = p.in_check();
    if (in_check) depth++;
    if (depth <= 0) return qsearch(p, alpha, beta, ply);

    if (ply > 0 && p.is_repetition()) return 0;

    if (!in_check && depth >= 3 && beta - alpha == 1 && null_ok && has_big_piece(p, p.side)
        && prev.flag != FLAG_NULL && p.halfmove > 0) {
        p.make_null();
        int sc = -search(p, depth - 4, -beta, -beta + 1, ply + 1, false, Move(0, 0, 0, FLAG_NULL));
        p.unmake_null();
        if (stop_search) return 0;
        if (sc >= beta) return beta;
    }

    if (depth >= 5 && tt_move.from == tt_move.to) {
        int dummy_a = alpha, dummy_b = beta;
        search(p, depth - 2, dummy_a, dummy_b, ply, null_ok, prev);
        tt_probe(p.hash, depth, alpha, beta, tt_score, tt_move, tt_flag, ply);
    }

    MoveList ml;
    p.gen_moves(ml);
    score_moves(p, ml, tt_move, ply, prev);

    int best_score = -INF;
    Move best_move;
    int flag = 2;
    int orig_alpha = alpha;

    for (int i = 0; i < ml.n; i++) {
        pick_next(ml, i);
        Move m = ml.moves[i];
        int us = p.side;
        p.make_move(m);
        if (p.king_attacked(us)) { p.unmake_move(m); continue; }

        int sc;
        if (i == 0) {
            sc = -search(p, depth - 1, -beta, -alpha, ply + 1, true, m);
        } else {
            int reduction = 0;
            if (depth >= 3 && i >= 4 && !in_check && !is_capture(p, m) && !is_promotion(m)) {
                reduction = 1;
                if (i >= 8) reduction = 2;
                if (depth >= 6 && i >= 14) reduction = 3;
                reduction = min(reduction, depth - 2);
            }
            sc = -search(p, depth - 1 - reduction, -alpha - 1, -alpha, ply + 1, true, m);
            if (sc > alpha && reduction > 0) {
                sc = -search(p, depth - 1, -alpha - 1, -alpha, ply + 1, true, m);
            }
            if (sc > alpha && sc < beta) {
                sc = -search(p, depth - 1, -beta, -alpha, ply + 1, true, m);
            }
        }
        p.unmake_move(m);
        if (stop_search) return 0;

        if (sc > best_score) {
            best_score = sc;
            best_move = m;
            if (sc > alpha) {
                alpha = sc;
                flag = 1;
                pv_table[ply][ply] = m;
                for (int j = ply + 1; j < pv_len[ply + 1]; j++) pv_table[ply][j] = pv_table[ply + 1][j];
                pv_len[ply] = pv_len[ply + 1];
                if (pv_len[ply] == 0) pv_len[ply] = ply + 1;
                if (alpha >= beta) {
                    flag = 3;
                    if (!is_capture(p, m)) {
                        killers[ply][1] = killers[ply][0];
                        killers[ply][0] = m;
                        int32_t& h = history_table[p.side][m.from][m.to];
                        h += depth * depth;
                        if (h > 1000000) h = 1000000;
                        if (ply > 0) countermoves[prev.from][prev.to] = m;
                    }
                    break;
                }
            }
        }
    }

    if (ml.n == 0) {
        return in_check ? -MATE + ply : 0;
    }

    if (best_move.from != best_move.to) tt_store(p.hash, depth, best_score, flag, best_move, ply);
    return best_score;
}

int qsearch(Position& p, int alpha, int beta, int ply) {
    if ((nodes & 2047) == 0 && timeout()) { stop_search = true; return 0; }
    nodes++;
    if (stop_search) return 0;
    if (ply >= MAX_PLY - 1) return evaluate(p);

    bool in_check = p.in_check();
    int stand = -INF;
    if (!in_check) {
        stand = evaluate(p);
        if (stand >= beta) return stand;
        if (stand > alpha) alpha = stand;
    }

    MoveList ml;
    p.gen_moves(ml, !in_check);
    score_moves_q(p, ml);

    int best = stand;
    for (int i = 0; i < ml.n; i++) {
        pick_next(ml, i);
        Move m = ml.moves[i];
        if (!in_check && !see_ge(p, m, 0)) continue;
        int us = p.side;
        p.make_move(m);
        if (p.king_attacked(us)) { p.unmake_move(m); continue; }
        int sc = -qsearch(p, -beta, -alpha, ply + 1);
        p.unmake_move(m);
        if (stop_search) return 0;
        if (sc > best) {
            best = sc;
            if (sc > alpha) {
                alpha = sc;
                if (alpha >= beta) break;
            }
        }
    }
    return best;
}

// ============ UCI ============

string move_to_uci(const Move& m) {
    string s;
    s += (char)('a' + file_of(m.from));
    s += (char)('1' + rank_of(m.from));
    s += (char)('a' + file_of(m.to));
    s += (char)('1' + rank_of(m.to));
    if (m.flag == FLAG_PROMO) s += "nbrq"[m.promo];
    return s;
}

Move parse_uci_move(Position& p, const string& s) {
    if (s.size() < 4) return Move();
    int from = (s[0] - 'a') + (s[1] - '1') * 8;
    int to = (s[2] - 'a') + (s[3] - '1') * 8;
    int promo = -1;
    if (s.size() > 4) {
        switch (s[4]) {
            case 'n': promo = KNIGHT; break;
            case 'b': promo = BISHOP; break;
            case 'r': promo = ROOK; break;
            case 'q': promo = QUEEN; break;
        }
    }
    MoveList ml;
    p.gen_legal_moves(ml);
    for (int i = 0; i < ml.n; i++) {
        Move m = ml.moves[i];
        if (m.from != from || m.to != to) continue;
        if (m.flag == FLAG_PROMO) {
            if (m.promo == promo) return m;
        } else return m;
    }
    return Move();
}

int compute_time() {
    if (time_limit_ms > 0) return time_limit_ms;
    return 1000;
}

void search_position_thread(int max_depth, int move_time_ms, int wtime, int btime, int winc, int binc) {
    start_time = chrono::steady_clock::now();
    nodes = 0;
    stop_search = false;
    memset(killers, 0, sizeof(killers));
    memset(history_table, 0, sizeof(history_table));
    memset(countermoves, 0, sizeof(countermoves));

    if (move_time_ms > 0) time_limit_ms = max(10, move_time_ms - 30);
    else {
        int my_time = (root_pos.side == WHITE) ? wtime : btime;
        int my_inc = (root_pos.side == WHITE) ? winc : binc;
        if (my_time <= 0) time_limit_ms = 100;
        else {
            int alloc = my_time / 25 + my_inc / 2;
            int cap = (int)((long long)my_time * 8 / 10);
            if (alloc > cap) alloc = cap;
            if (alloc < 5) alloc = 5;
            time_limit_ms = max(10, alloc - 30);
        }
    }

    Move best_move;
    int best_score = 0;
    int d = 1;
    int maxd = (max_depth > 0) ? max_depth : MAX_PLY - 2;

    while (d <= maxd) {
        int sc = search(root_pos, d, -INF, INF, 0, true, Move());
        if (stop_search) break;
        if (pv_len[0] > 0) {
            best_move = pv_table[0][0];
            best_score = sc;
        }
        auto now = chrono::steady_clock::now();
        auto el = chrono::duration_cast<chrono::milliseconds>(now - start_time).count();
        cout << "info depth " << d << " score ";
        if (sc > MATE - MAX_PLY) cout << "mate " << ((MATE - sc + 1) / 2);
        else if (sc < -MATE + MAX_PLY) cout << "mate " << (-((MATE + sc + 1) / 2));
        else cout << "cp " << sc;
        cout << " nodes " << nodes << " time " << el << " pv";
        for (int i = 0; i < pv_len[0]; i++) cout << " " << move_to_uci(pv_table[0][i]);
        cout << endl;
        if (sc > MATE - MAX_PLY || sc < -MATE + MAX_PLY) break;
        if (el > (long long)time_limit_ms * 4 / 5) break;
        d++;
    }

    if (best_move.from == best_move.to) {
        MoveList ml;
        root_pos.gen_legal_moves(ml);
        if (ml.n > 0) best_move = ml.moves[0];
    }
    cout << "bestmove " << move_to_uci(best_move) << endl;
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    init_tables();
    init_zobrist();
    init_pesto();
    init_tt(64);

    string line;
    thread search_thread;

    while (getline(cin, line)) {
        istringstream iss(line);
        string token;
        if (!(iss >> token)) continue;

        if (token == "uci") {
            cout << "id name Hipopótamo Guloso da Pérsia Chupanso Manga\n";
            cout << "id author EduardoWebDev\n";
            cout << "option name Hash type spin default 64 min 1 max 1024\n";
            cout << "option name Threads type spin default 1 min 1 max 1\n";
            cout << "uciok" << endl;
        } else if (token == "isready") {
            cout << "readyok" << endl;
        } else if (token == "ucinewgame") {
            stop_search = true;
            if (search_thread.joinable()) search_thread.join();
            init_tt(TT_SIZE_MB);
            root_pos.set_fen("rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1");
        } else if (token == "setoption") {
            string name, value;
            iss >> name; iss >> name;
            if (name == "Hash") {
                iss >> value; iss >> value;
                int mb = atoi(value.c_str());
                if (mb < 1) mb = 1;
                if (mb > 1024) mb = 1024;
                init_tt(mb);
            }
        } else if (token == "position") {
            stop_search = true;
            if (search_thread.joinable()) search_thread.join();
            string tp;
            iss >> tp;
            if (tp == "startpos") {
                root_pos.set_fen("rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1");
                string mv;
                iss >> mv;
                if (mv == "moves") {
                    while (iss >> mv) {
                        Move m = parse_uci_move(root_pos, mv);
                        if (m.from == m.to) break;
                        root_pos.make_move(m);
                    }
                }
            } else if (tp == "fen") {
                string fen;
                string part;
                while (iss >> part && part != "moves") fen += part + " ";
                root_pos.set_fen(fen);
                string mv;
                iss >> mv;
                if (mv == "moves") {
                    while (iss >> mv) {
                        Move m = parse_uci_move(root_pos, mv);
                        if (m.from == m.to) break;
                        root_pos.make_move(m);
                    }
                }
            }
        } else if (token == "go") {
            stop_search = true;
            if (search_thread.joinable()) search_thread.join();
            stop_search = false;
            int wtime = -1, btime = -1, winc = 0, binc = 0, movetime = -1, depth = -1;
            string tk;
            while (iss >> tk) {
                if (tk == "wtime") iss >> wtime;
                else if (tk == "btime") iss >> btime;
                else if (tk == "winc") iss >> winc;
                else if (tk == "binc") iss >> binc;
                else if (tk == "movetime") iss >> movetime;
                else if (tk == "depth") iss >> depth;
                else if (tk == "infinite") { movetime = -1; depth = -1; }
            }
            int wt = (wtime > 0) ? wtime : 0;
            int bt = (btime > 0) ? btime : 0;
            time_limit_ms = 0;
            search_thread = thread(search_position_thread, depth, movetime, wt, bt, winc, binc);
        } else if (token == "stop") {
            stop_search = true;
            if (search_thread.joinable()) search_thread.join();
        } else if (token == "quit") {
            stop_search = true;
            if (search_thread.joinable()) search_thread.join();
            break;
        }
    }

    stop_search = true;
    if (search_thread.joinable()) search_thread.join();
    return 0;
}
