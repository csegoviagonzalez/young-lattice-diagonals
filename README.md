# Young-lattice diagonals with symmetric polynomials

Lean companion to the [paper by Ricardo Gómez-Aíza and Carlos Segovia](https://arxiv.org/abs/2608.22561).

The [guide to the formalization](FORMALIZATION.md) links the main results in §§2–7 to their Lean statements and explains the scope of the proofs. Two places to start are [Espinosa’s Assembly Theorem](YoungLattice.lean#L757) and [the logarithmically weighted asymptotic](Bridge.lean#L165).

## Verify the proofs in Visual Studio Code

1. Follow the [official Lean setup guide](https://lean-lang.org/install/) to install Visual Studio Code, its Lean 4 extension and Elan. Make sure Git is installed.
2. Clone the repository or extract the ZIP archive. In VS Code, choose **File → Open Folder** and select the folder containing both `lean-toolchain` and `lakefile.toml`.
3. Choose **Terminal → New Terminal**. On macOS or Linux, run the following command in that folder.

```bash
bash preparar.sh
```

The first run needs an internet connection. Elan selects **Lean 4.37.1** from [lean-toolchain](lean-toolchain). Lake retrieves **Mathlib v4.37.1** and the dependencies pinned in [lake-manifest.json](lake-manifest.json). The script requests the compiled Mathlib files needed for this project, then checks all four modules with warnings treated as errors.

A successful run ends with **All four modules passed.** To repeat the check after setup, run `bash verificar.sh`.

## Read the audit

Open [Audit.lean](Audit.lean) and expand **All Messages** in Lean InfoView. The three summary lines correspond to `YoungLattice`, `YoungAnalysis` and `Bridge`. The ⓘ symbol marks informational output. The lines that say `depends on axioms` report the axioms used by selected results.

The [audit loop](Audit.lean#L10) checks every declaration in the three mathematical modules, including private results. It fails if a declaration depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound`, including `sorryAx`. Compare your output with the [recorded Linux run](verification.txt).

If Lean reports `unknown module prefix 'Mathlib'`, check that you opened the whole project folder. Run `bash preparar.sh` there and wait for it to finish. If the editor still shows the previous error, open the Command Palette with **⇧⌘P** on macOS or **Ctrl+Shift+P** on Linux and select **Lean 4: Restart File**.

The Lean development was prepared with assistance from ChatGPT.
