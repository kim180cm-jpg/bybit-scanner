@echo off
chcp 65001 >nul
cd /d "%~dp0"
title Orderblock Scanner
where python >nul 2>nul
if %errorlevel%==0 (
  python scanner.py
) else (
  where py >nul 2>nul
  if %errorlevel%==0 (
    py scanner.py
  ) else (
    echo Python is not installed. Install it from python.org and check "Add python.exe to PATH".
    pause
  )
)
