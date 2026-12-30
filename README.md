# GitManager 课题组版 Git 备份工具（V1.1）

> 详细操作说明：[操作说明_导师.md](./操作说明_导师.md) · [操作说明_学生.md](./操作说明_学生.md)

基于 **V1.1 原版简洁界面** 升级，支持 **极简共享令牌模式（导师发 1 个令牌，学生自动建私有库并互看下载）+ 备份下拉选仓库 + 可选子目录同步 + 默认安全推送 + 令牌本地加密 + 批量备份与防呆日志**。

---

## 一、怎么启动

1. **直接运行源码（推荐当前使用）**：双击 `启动Git可视化界面.bat`（需电脑已安装 Python 3 与 Git）。
2. **打包成免安装 `.exe`**：在本目录执行：
   ```bat
   py -3 -m pip install pyinstaller
   py -3 -m PyInstaller --noconfirm --clean --workpath build --distpath . Git工程版本管理.spec
   ```
   *(注：`Git工程版本管理.exe` 为原版打包文件，如需运行 V1.1 新功能请双击 `启动Git可视化界面.bat` 或按上述命令重新打包。)*

---

## 二、文件说明

| 文件 | 说明 |
| --- | --- |
| `git_gui.py` | 工具主源码（单文件，零第三方依赖） |
| `启动Git可视化界面.bat` | 一键启动源码界面 |
| `Git工程版本管理.ico` / `.png` | 程序图标 |
| `Git工程版本管理.spec` / `version_info.txt` | PyInstaller 打包配置与 V1.1 版本信息 |
| `操作说明_导师.md` | 导师 / 管理员配置与日常管控说明 |
| `操作说明_学生.md` | 学生成员下载、备份与协同使用说明 |

---

## 三、注意事项

- 首次运行会在工具目录生成：`git_remote_secrets.dat`（DPAPI 加密令牌）、`security_config.json`、`projects_registry.json`、`audit_log.jsonl`、`git_gui_state.json`、`git_gui.log`，**不要把它们提交到任何仓库**（工具已自动加入 `.git/info/exclude`）。
- 单个文件超过 **100 MB** 会被阻止上传，建议给工程配置好 `.gitignore`。
- 令牌默认用 **Windows DPAPI** 本地加密保存（公用机可选「仅本次运行临时使用」），请勿把令牌外泄或提交到任何公开仓库。
