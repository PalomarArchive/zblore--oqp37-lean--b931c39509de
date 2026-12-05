/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Solution

/-!
# Axioms of the main results

Fails if the proof of any of the four theorems stated in `Challenge.lean` comes to depend on
anything beyond Lean's three standard axioms.
-/

/--
info: 'OpenQuantumProblem37.diamondNorm_stabilization' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OpenQuantumProblem37.diamondNorm_stabilization

/--
info: 'OpenQuantumProblem37.stronger_submultiplicativity_diamond_norm.variants.inv_sqrt_two' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OpenQuantumProblem37.stronger_submultiplicativity_diamond_norm.variants.inv_sqrt_two

/--
info: 'OpenQuantumProblem37.stronger_submultiplicativity_diamond_norm.variants.hermitian_preserving' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  OpenQuantumProblem37.stronger_submultiplicativity_diamond_norm.variants.hermitian_preserving

/--
info: 'OpenQuantumProblem37.stronger_submultiplicativity_diamond_norm' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OpenQuantumProblem37.stronger_submultiplicativity_diamond_norm
