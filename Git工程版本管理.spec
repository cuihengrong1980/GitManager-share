# -*- mode: python ; coding: utf-8 -*-

import os


a = Analysis(
    [os.path.join(SPECPATH, 'git_gui.py')],
    pathex=[SPECPATH],
    binaries=[],
    datas=[('Git工程版本管理.ico', '.')],
    hiddenimports=[],
    hookspath=[],
    hooksconfig={},
    runtime_hooks=[],
    excludes=[],
    noarchive=False,
    optimize=0,
)
pyz = PYZ(a.pure)

exe = EXE(
    pyz,
    a.scripts,
    a.binaries,
    a.datas,
    [],
    name='Git工程版本管理',
    debug=False,
    bootloader_ignore_signals=False,
    strip=False,
    upx=True,
    upx_exclude=[],
    runtime_tmpdir=None,
    console=False,
    disable_windowed_traceback=False,
    argv_emulation=False,
    target_arch=None,
    codesign_identity=None,
    entitlements_file=None,
    icon=os.path.join(SPECPATH, 'Git工程版本管理.ico'),
    version=os.path.join(SPECPATH, 'version_info.txt'),
)
