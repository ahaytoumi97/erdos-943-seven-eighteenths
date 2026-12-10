/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Erdos943SevenEighteenths.FCDefs
public import Mathlib.Tactic.CongrExclamation

/-!
# A lemma from Formal Conjectures

A verbatim copy of `AdditiveCombinatorics.sumRep_def` from
`FormalConjecturesForMathlib/Combinatorics/Additive/Convolution.lean` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
at commit `fc4acdfc6e94637dcd55e7067329bef24859ec82`.
-/

@[expose] public section

namespace AdditiveCombinatorics

open Finset Set

variable {R : Type*} [Semiring R]

open scoped Classical in
@[simp]
lemma sumRep_def (A : Set ℕ) (n : ℕ) :
    sumRep A n = ((antidiagonal n).filter (fun (p : ℕ × ℕ) ↦ p.1 ∈ A ∧ p.2 ∈ A)).card := by
  simp only [sumRep, sumConv, indicatorOne, indicator, mul_ite, mul_one, mul_zero]
  push_cast [← ite_and, card_filter, and_comm]
  congr!

end AdditiveCombinatorics
