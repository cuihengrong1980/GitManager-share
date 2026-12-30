@echo off
chcp 65001 >nul
cd /d "%~dp0"

where py >nul 2>nul
if %errorlevel%==0 (
    py -3 "%~dp0git_gui.py"
) else (
    where python >nul 2>nul
    if %errorlevel%==0 (
        python "%~dp0git_gui.py"
    ) else (
        echo 未找到 Python。请安装 Python 3 后再运行。
        pause
    )
)
