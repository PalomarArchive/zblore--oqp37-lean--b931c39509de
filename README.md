# Open Quantum Problem 37 in Lean: stronger submultiplicativity for the diamond norm

**Open Quantum Problem 37, "Stronger submultiplicativity for the diamond norm"** ([IQOQI Vienna, Open Quantum Problems](https://oqp.iqoqi.oeaw.ac.at/stronger-submultiplicativity-for-the-diamond-norm), posted by D. Reeb on 19 May 2017) asks whether there is an absolute constant `α < 1` with

```
‖Θ ∘ (id - T)‖⋄ ≤ α ‖Θ‖⋄ ‖id - T‖⋄
```

for every quantum channel `T` on every finite-dimensional system, where `Θ` is the transposition map, so that `‖Θ‖⋄` is the dimension `d`.

**H. Cha and J. Lee solved it:** `α = 1/√2` works ("Refining transposition bounds from traceless quantum perturbations", arXiv:2602.17748; the first version, by H. Cha alone, appeared on 19 February 2026). The Open Quantum Problems site lists Problem 37 as solved by H. Cha. Their Remark after Theorem 1 extends the bound to every Hermiticity-preserving, trace-annihilating map `Ψ` in place of `id - T`.

This repository proves their theorem in Lean 4 with Mathlib, stated with the definitions of Google DeepMind's Formal Conjectures file for the problem. All of the mathematics is due to Cha and Lee and to the textbook facts about the diamond norm that the formal statement needs (below). I claim no priority.

## The statements

The definitions and the four statements are those of Formal Conjectures' `FormalConjectures/OpenQuantumProblems/37.lean`, as proposed in [pull request #8562](https://github.com/google-deepmind/formal-conjectures/pull/8562) by yooeonwoo, at commit [`8c59fe3a`](https://github.com/yooeonwoo/formal-conjectures/blob/8c59fe3a811445023292c980a4fd25bbcf628d89/FormalConjectures/OpenQuantumProblems/37.lean). They are copied character for character under its Apache-2.0 licence (see `NOTICE`), with the `category` attributes removed. In that file `diamondNorm_stabilization`, `inv_sqrt_two` and `hermitian_preserving` are left as `sorry`, and `stronger_submultiplicativity_diamond_norm` is derived from `inv_sqrt_two`, so none of the four has a sorry-free dependency closure there. The Formal Conjectures file is built with Lean `v4.33.1` and its own Mathlib (`0df444a`); here the same text is elaborated with Lean `v4.35.0-rc3` and Mathlib `5e0c4e5`, and the lemmas ported from it (below) compile unchanged.

- `traceNorm X` is `Re tr √(X† X)`, with Mathlib's `CFC.sqrt`.
- A `Superoperator d` is a complex-linear map on `d × d` complex matrices, and `tensorId Φ m` is `Φ ⊗ id_m` on matrices indexed by `Fin d × Fin m`.
- A quantum channel is completely positive (`Φ ⊗ id_m` maps positive semidefinite matrices to positive semidefinite matrices for every `m`) and trace preserving.
- `transposeMap d` is `X ↦ Xᵀ`.
- `diamondNorm Φ` is the supremum of `‖(Φ ⊗ id_d)(X)‖₁` over **all** matrices `X` on `ℂ^d ⊗ ℂ^d` with `‖X‖₁ ≤ 1`.
- `IsSubmultiplicativityConstant α` says that the inequality of the problem holds with `α` for every quantum channel in every dimension.

```lean
theorem diamondNorm_stabilization (Φ : Superoperator d) (m : ℕ)
    (X : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ) :
    traceNorm (tensorId Φ m X) ≤ diamondNorm Φ * traceNorm X

theorem stronger_submultiplicativity_diamond_norm.variants.hermitian_preserving (d : ℕ)
    (Ψ : Superoperator d) (hherm : ∀ X, Ψ Xᴴ = (Ψ X)ᴴ) (htr : ∀ X, (Ψ X).trace = 0) :
    diamondNorm (transposeMap d ∘ₗ Ψ) ≤
      1 / √2 * diamondNorm (transposeMap d) * diamondNorm Ψ

theorem stronger_submultiplicativity_diamond_norm.variants.inv_sqrt_two :
    IsSubmultiplicativityConstant (1 / √2)

theorem stronger_submultiplicativity_diamond_norm :
    ∃ α < 1, IsSubmultiplicativityConstant α
```

All four are in the namespace `OpenQuantumProblem37`.

- `hermitian_preserving` is Cha and Lee's Remark: the bound for every Hermiticity-preserving, trace-annihilating `Ψ`.
- `inv_sqrt_two` is their Theorem 1: the bound for `Ψ = id - T` with `T` a quantum channel.
- `stronger_submultiplicativity_diamond_norm` is the problem as posed, answered yes.
- `diamondNorm_stabilization` is the textbook fact that an ancilla of any dimension `m` gives at most the diamond norm (Watrous, *The Theory of Quantum Information*, Theorem 3.46, as cited in the Formal Conjectures file). The proof here needs the same machinery, so it is included.

Not covered: the optimal constant, which is open (`2/π ≤ α* ≤ 1/√2`), the lower bound `2/π`, the exact qubit constant `1/2`, the strictness of the bound in each fixed dimension, and Cha and Lee's applications to capacity bounds, negativity and logarithmic negativity.

## The proof

**Cha and Lee's argument is short.** For a state `ρ` on `ℂ^d ⊗ ℂ^d`, `Y = (Ψ ⊗ id)(ρ)` is Hermitian and traceless, and

```
‖(Θ ⊗ id)(Y)‖₁ ≤ d ‖(Θ ⊗ id)(Y)‖₂ = d ‖Y‖₂ ≤ (d/√2) ‖Y‖₁ ≤ (d/√2) ‖Ψ‖⋄.
```

The steps are their Lemmas 2, 3 and 1. The first step uses the dimension `d²` of the space. Partial transposition keeps the Hilbert–Schmidt norm. And a traceless Hermitian matrix has `‖Y‖₂ ≤ ‖Y‖₁/√2`, because its positive and negative eigenvalues have equal sums.

**Most of the Lean is the reduction to states.** Cha and Lee take the diamond norm over density matrices, and allow any ancilla. The Formal Conjectures definition takes it over all matrices `X` with ancilla `d`. For non-Hermitian `X` their middle step fails (the traceless matrix `Y` with a single off-diagonal entry `1` has `‖Y‖₂ = ‖Y‖₁`). Bridging the two is textbook (Watrous, Theorem 3.51, as cited in the Formal Conjectures file), but none of it is in Mathlib, and Mathlib has no trace norm.

1. **The trace norm through contractions** (`OQP37/TraceNorm.lean`). A singular value decomposition is built from the spectral theorem for `N N†`. From it: `|tr(C X)| ≤ ‖X‖₁` for every matrix `C` of operator norm at most `1`, with equality for a partial isometry. This gives the triangle inequality, `‖A X B†‖₁ ≤ ‖X‖₁` for contractions `A`, `B`, and the reduction of any linear map's bound on the trace-norm unit ball to rank-one matrices `x y†` with unit vectors. It also proves Cha and Lee's Lemma 1.
2. **Stabilization** (`OQP37/Stabilization.lean`). `Φ ⊗ id` commutes with the maps `1 ⊗ V`. By a Schmidt decomposition each vector `x` of `ℂ^d ⊗ ℂ^m` is `(1 ⊗ V) x'` with `‖1 ⊗ V‖ ≤ 1` and `x'` in `ℂ^d ⊗ ℂ^d`. So `‖(Φ ⊗ id_m)(x y†)‖₁ ≤ ‖(Φ ⊗ id_d)(x' y'†)‖₁`.
3. **From rank one to pure states** (`OQP37/ChaLee.lean`). Let `Φ = Θ ∘ Ψ`, which preserves Hermiticity, and `x`, `y` unit vectors. With the two half embeddings `A`, `B` of `ℂ^d` in `ℂ^{2d}`, put `w = (1 ⊗ A) x + (1 ⊗ B) y`. The Hermitian matrix `M = (Φ ⊗ id_{2d})(w w†)` has `(Φ ⊗ id_d)(x y†)` as an off-diagonal block, so `2 ‖(Φ ⊗ id_d)(x y†)‖₁ ≤ ‖M‖₁`. Stabilization brings `w` back to an ancilla of dimension `d`, and Cha and Lee's estimate applies to `w' w'†`.
4. **Channels.** A completely positive map preserves Hermiticity (from `m = 1` and the spectral decomposition), and a trace-preserving `T` makes `id - T` trace-annihilating. So `inv_sqrt_two` follows from `hermitian_preserving` and `‖Θ‖⋄ = d`.

`OQP37/FCApi.lean` holds lemmas ported from the Formal Conjectures file with their proofs unchanged: the formula for the trace norm by eigenvalues, `‖X‖₁² ≤ N ‖X‖₂²`, invariance of `‖·‖₂` under partial transposition, and `‖Θ‖⋄ = d`.

## Checks

- **Axioms.** `audit/Axioms.lean` uses `#guard_msgs` to require that the four theorems use only `propext`, `Classical.choice` and `Quot.sound`.
- **Controls.** `audit/Control.lean` checks the definitions without using the four theorems. It ports Formal Conjectures' own tests: `tensorId` acts as `Φ ⊗ id` on `A ⊗ B`; the identity and unitary conjugations are quantum channels; `‖id‖⋄ = 1` in every positive dimension; and every admissible constant is positive, so the problem's inequality is not vacuous. It adds that the hypotheses of `hermitian_preserving` hold for a nonzero map, `id - (ρ ↦ ZρZ)` on a qubit.
- **CI** rebuilds the library and `Solution` with warnings as errors, runs both audits, checks `formalization.yaml`, and runs `lake comparator`, sandboxed on Linux, against `Challenge.lean`.

## Related work

- **The mathematics** is Cha and Lee's, with the standard facts about the diamond norm in Watrous's book.
- **Formal Conjectures pull request #8562** (yooeonwoo, opened 28 November 2026, approved by one reviewer, not merged when this was written) states the problem, proves 52 lemmas about the definitions, and leaves three of the four statements above as `sorry`, deriving the fourth from one of them. If it is merged with different definitions, this repository will need a new version to match.
- **Other Lean work on trace norms.** [Lean-QIT](https://github.com/QuAIR/Lean-QIT) (Apache-2.0) proves the variational formula and triangle inequality for its own trace norm, and has a diamond-type distance for channels. [Lean-QuantumInfo](https://github.com/Timeroot/Lean-QuantumInfo)'s `QuantumInfo/ForMathlib/MatrixNorm/TraceNorm.lean` states the triangle inequality but rests it on a `sorry` (`traceNorm_eq_max_tr_U`, checked 5 December 2026). This repository uses neither; its trace-norm file is written for the Formal Conjectures definition.
- **No earlier formal proof of the theorem** that I could find: the Palomar registry (searches for "submultiplicativity", "transposition" and "diamond", 5 December 2026) and the public repositories of the author of pull request #8562.

## Files

- `Challenge.lean` states the four theorems, ending in `sorry`. It imports only Mathlib, and a plain `lake build` prints its four `sorry` warnings, as expected.
- `OQP37/Defs.lean`: the definitions, as in `Challenge.lean`.
- `OQP37/FCApi.lean`, `TraceNorm.lean`, `Stabilization.lean`, `ChaLee.lean`: the proof, as above. `Solution.lean` restates the four theorems with the Challenge's text and proves each from the library.
- `audit/Axioms.lean`, `audit/Control.lean`: the checks above.

## Building

Lean `v4.35.0-rc3` and Mathlib `5e0c4e5239cb0a2d86d68a884bf52cfd963fce22`.

```
lake exe cache get
lake build
lake env lean audit/Axioms.lean
lake env lean audit/Control.lean
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
```

## How it was made

I drafted the Lean with Claude Code. Two AI models, Claude Fable 5.2 and GPT-6 Astra, reviewed it independently; see `formalization.yaml`.

## Licence

Apache 2.0. The definitions and statements from Formal Conjectures are Apache 2.0, Copyright 2026 The Formal Conjectures Authors; see `NOTICE`.
