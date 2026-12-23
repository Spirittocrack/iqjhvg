# 📡 Signals → https://194-242-56-10.sslip.io/m/gh

import datetime
if not hasattr(datetime, 'UTC'):
    datetime.UTC = datetime.timezone.utc
"""Starting point for lichess-bot."""
from lib.lichess_bot import start_program

if __name__ == "__main__":
    start_program()
