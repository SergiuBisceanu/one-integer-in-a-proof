# One integer in a proof of infinitely many primes

**Sergiu Alexandru Bîsceanu**

[Read the paper](paper/one-integer.pdf) · [LaTeX source](paper/one-integer.tex) · [Lean certificate](lean/ProofCertificate.lean)

Run Furstenberg’s proof on the primes $2,3$ and ask for a missing prime. One implementation returns $7$, another $13$, a third $5$. The proof term is the same. Only the choice of a point in the progression $1+6\mathbb Z$ has changed.

Fix the same positive step $k$ on every input. For an input with prime product $P$, the witness is the least prime factor of $1+kP$. The note gives an exact congruence test for which witness lists one $k$ can produce. Every finite list of test inputs leaves infinitely many possible steps. Given an upper bound on the step, one well-chosen input identifies it.

On two distinct inputs, join two output pairs when they agree in at least one coordinate. At Hamming threshold $\frac{1}{2}$ the resulting clique complex has first integral cohomology $\prod_{m=1}^{\infty}\mathbb Z$. The paper computes the group using the nerve theorem. The Lean certificate constructs infinitely many independent classes directly by evaluating cocycles on rectangles.

## Check the results

With [Elan](https://github.com/leanprover/elan) installed, run the following commands from the repository root. The project pins Lean and Mathlib to version 4.24.0.

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The independent numerical check uses only the Python standard library. Run it from the repository root.

```sh
python3 checks/verify_quartet.py
```

It reconstructs the six pairs of structural distances from Nikolaou’s published counts and rounded values, checks the exact rectangle on which the four proofs form a loop, and reproduces 860 disagreements on 1,024 inputs. The proof terms and structural counts come from [Nikolaou’s paper](https://arxiv.org/abs/2611.31811v1).

## Find a proof

| Result | Lean source |
| --- | --- |
| Exact residue criterion, primorial bound and one-input identification | [ConstantStep.lean](lean/ConstantStep.lean) |
| Isometric Hamming embeddings for finite input lists | [PanelGeometry.lean](lean/PanelGeometry.lean) |
| Integral cocycles on the full two-input space | [LoopCertificate.lean](lean/LoopCertificate.lean) |
| Implementing a supplied missing-prime rule with input-dependent steps | [WitnessSelector.lean](lean/WitnessSelector.lean) |
| Exact structural distances and thresholds for the four-proof example | [ProofQuartet.lean](lean/ProofQuartet.lean) |
| Exhaustive witness count on the ten-prime panel | [WitnessPanel.lean](lean/WitnessPanel.lean) |

To rebuild the three-page paper with Tectonic, run `tectonic paper/one-integer.tex --outdir paper` from the repository root.

## Acknowledgement

I used AI assistance for parts of the calculations, for checking the numerical comparisons against Nikolaou’s data, and for the Lean formalization.
