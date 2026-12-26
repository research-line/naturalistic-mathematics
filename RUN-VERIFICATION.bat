@echo off
REM Deterministic verification launcher for Naturalistic Mathematics I-III
REM Pure ASCII batch launcher (Policy P-022)
setlocal
set PYTHONIOENCODING=utf-8
set PYTHONDONTWRITEBYTECODE=1

where python >nul 2>nul
if errorlevel 1 (
    echo [ERROR] Python 3.10+ not found in PATH.
    exit /b 1
)

python -B -X utf8 "%~dp0scripts\run_all_verifications.py"
if errorlevel 1 exit /b 1

python -B -X utf8 -m pytest "%~dp0tests"
exit /b %ERRORLEVEL%
