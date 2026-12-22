#!/usr/bin/env bash
# Skip seven-state runs for machines that were settled on 2026-12-22 (315, 13820, 40554) and for the control 23649.
while pgrep -u "$USER" -f run-neo.sh > /dev/null; do
  pkill -u "$USER" -f "wdfa.py (23649|13820|40554|315) 7 " 2>/dev/null
  sleep 15
done
