import os
import sys
import subprocess
import threading
import time
import gradio as gr
import spaces
import datetime
import enum
if not hasattr(datetime, 'UTC'):
    datetime.UTC = datetime.timezone.utc
if not hasattr(enum, 'StrEnum'):
    class StrEnum(str, enum.Enum):
        def __str__(self):
            return str(self.value)
    enum.StrEnum = StrEnum
@spaces.GPU
def isca_gpu():
    return "OK"
def run_bot():
    while True:
        print("Iniciando o Hipopótamo...", flush=True)
        try:
            process = subprocess.Popen([sys.executable, "lichess-bot.py"])
            process.wait()
            print("O bot caiu. Aguardando 60 segundos para reiniciar (evitar Rate Limit)...", flush=True)
        except Exception as e:
            print(f"Erro no subprocesso: {e}", flush=True)
    time.sleep(60)
threading.Thread(target=run_bot, daemon=True).start()
def status():
    return "Hipogula ta vivo e caçando!"
demo = gr.Interface(fn=status, inputs=[], outputs="text", title="Status do Hipogula")
if __name__ == "__main__":
    demo.launch(server_name="0.0.0.0", server_port=7860)