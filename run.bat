@echo off
cd /d "%~dp0"
where python >nul 2>nul
if %errorlevel%==0 (
  python scanner.py
  goto end
)
where py >nul 2>nul
if %errorlevel%==0 (
  py scanner.py
  goto end
)
echo Python not found. Install from https://www.python.org/downloads/
echo Check "Add python.exe to PATH" during install.
:end
pause
