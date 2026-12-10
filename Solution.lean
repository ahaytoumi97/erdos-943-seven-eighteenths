/-
Copyright 2026 Adam Haytoumi.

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

public import Erdos943SevenEighteenths.Proof

/-!
# Erdős Problem 943: the solution of `Challenge.lean`

The definitions of the statement are in `Erdos943SevenEighteenths/FCDefs.lean`, with the same text
and imports as in `Challenge.lean`. The proof is `Erdos943.sumRep_isBigO_rpow_seven_eighteenths`
in `Erdos943SevenEighteenths/Proof.lean`.
-/

@[expose] public section

open AdditiveCombinatorics Nat Filter

namespace Erdos943

/--
Let $A$ be the set of powerful numbers (`Nat.Powerful`, which holds for $0$) and let
$1_A\ast 1_A(n)$ (`sumRep {n | Powerful n} n`) be the number of ordered pairs $(a, b) \in A^2$ with
$a + b = n$. For every $\varepsilon > 0$, $1_A\ast 1_A(n) \ll n^{7/18+\varepsilon}$: the function
$n \mapsto 1_A\ast 1_A(n)$ is $O(n^{7/18+\varepsilon})$ as $n \to \infty$.

There are $\ll n^{1/2}$ powerful numbers up to $n$, so $1_A\ast 1_A(n) \ll n^{1/2}$ trivially.
-/
theorem erdos_943.variants.upper_bound_seven_eighteenths :
    ∀ ε > (0 : ℝ), (fun n : ℕ ↦ (sumRep {n | Powerful n} n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((7 : ℝ) / 18 + ε) :=
  fun _ε hε ↦ sumRep_isBigO_rpow_seven_eighteenths hε

end Erdos943
