/-
Copyright 2025 The Formal Conjectures Authors.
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

public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Erdős Problem 943: $1_A\ast 1_A(n) \ll n^{7/18+\varepsilon}$

Let $A$ be the set of powerful numbers. Erdős Problem 943
([erdosproblems.com/943](https://www.erdosproblems.com/943)) asks whether
$1_A\ast 1_A(n) = n^{o(1)}$. That problem remains open. The theorem below is a weaker bound.

The definitions are verbatim copies of the definitions of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
at commit `fc4acdfc6e94637dcd55e7067329bef24859ec82`:

- `Set.indicatorOne` and the notation `𝟙_A`, from
  `FormalConjecturesForMathlib/Algebra/Group/Indicator.lean`;
- `AdditiveCombinatorics.sumConv`, the notation `∗` and `AdditiveCombinatorics.sumRep`, from
  `FormalConjecturesForMathlib/Combinatorics/Additive/Convolution.lean`;
- `Nat.Full` and `Nat.Powerful`, from `FormalConjecturesForMathlib/Data/Nat/Full.lean`.

`Erdos943SevenEighteenths/FCDefs.lean` contains the same definitions with the same imports.
The theorem has the name and the statement of the variant
`Erdos943.erdos_943.variants.upper_bound_seven_eighteenths` proposed for
`FormalConjectures/ErdosProblems/943.lean`. It uses the same `open` declarations as that file.
In Mathlib v4.36.0 `Set` is a structure, so the statement names the set `{n | Powerful n}`.
On the Mathlib of formal-conjectures (v4.33.1) a set is a predicate, and `erdos_943` writes
`sumRep Powerful n` for the same function.

`Nat.Powerful 0` holds, so $1_A\ast 1_A(n)$ counts the pairs $(0, n)$ and $(n, 0)$ when $n$ is
powerful. This changes it by at most $2$.
-/

@[expose] public section

namespace Set

variable {α R : Type*} [One R] [Zero R] (A : Set α)

/-- A polymorphic indicator function `𝟙_A` which is `1` on `A` and `0` outside. -/
noncomputable def indicatorOne : α → R := indicator A (fun _ ↦ 1)

scoped notation "𝟙_" A:max => indicatorOne A

end Set

namespace AdditiveCombinatorics

open Finset Set

variable {R : Type*} [Semiring R]

/-- The sum convolution of two functions `f, g : ℕ → R`, also known as the Cauchy product.
`(f ∗ g) n = ∑_{a+b=n} f(a)g(b)`. -/
def sumConv (f g : ℕ → R) (n : ℕ) : R := ∑ p ∈ antidiagonal n, f p.1 * g p.2

infixl:70 " ∗ " => sumConv

/-- The number of sum representations is the sum convolution of `A`'s indicator
function with itself: $1_A\ast 1_A(n)$. -/
noncomputable def sumRep (A : Set ℕ) : ℕ → ℕ := (𝟙_A ∗ 𝟙_A)

end AdditiveCombinatorics

namespace Nat

/--
A natural number $n$ is said to be $k$-full (or $k$-powerful) if for every prime factor $p$ of $n$,
the $k$-th power $p^k$ also divides $n$.
-/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

/--
A [Powerful number](https://en.wikipedia.org/wiki/Powerful_number) is a natural number $n$ where
for every prime divisor $p$, $p^2$ divides $n$.
Powerful numbers are also known as "squareful", "square-full", or "$2$-full".
-/
abbrev Powerful : ℕ → Prop := (2).Full

end Nat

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
      fun n : ℕ ↦ (n : ℝ) ^ ((7 : ℝ) / 18 + ε) := by
  sorry

end Erdos943
