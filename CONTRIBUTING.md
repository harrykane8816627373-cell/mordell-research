# Contributing to Mordell Distance Product Research

Independent reproductions, small verifier tests and documentation fixes are welcome in English or Chinese.

## Report a reproduction

Start with a clean checkout. Run these commands from the repository root using Python 3.12.

```sh
git rev-parse HEAD
python --version
python -B -S -O scripts/verify_current.py
```

The default suite checks navigation and selected small cases. For a specific proof, follow the [reproduction guide](docs/REPRODUCING.md). In a GitHub issue, include the commit, OS, tool versions, exact command, expected result and actual output. For a mismatch, include the first failing certificate or node if known. Remove private paths and credentials.

## Propose a change

- Keep each pull request focused on one change. Include the commands you ran and identify any checks you skipped.
- Preserve frozen certificates and their manifests byte for byte. If an input needs correction, explain the discrepancy and supply a separate reproducible example.
- Keep third-party notices and attribution intact. Identify the source and license of any imported material.
- Distinguish numerical observations, exact certificate checks and Lean proofs. List any hypotheses still required by a theorem.

For Lean changes, use the pinned toolchain and run the audit from the repository root.

```sh
cd formalization
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

## 中文说明

欢迎提交独立复现报告、验证器测试和文档修正。请附上提交号、系统、工具版本、完整命令和实际输出。若结果不同，请指出首个不一致的证书或节点。保留冻结证书、校验清单及第三方署名。修改证明时，请列明仍需满足的假设与尚未执行的检查。
