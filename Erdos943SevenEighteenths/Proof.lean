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

public import Erdos943SevenEighteenths.FCLemmas
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination

/-!
# Erdős Problem 943: the bound $r(n) \ll_\varepsilon n^{7/18 + \varepsilon}$

*Reference:* [erdosproblems.com/943](https://www.erdosproblems.com/943)

Let $A$ be the set of powerful numbers and let $r(n) = 1_A \ast 1_A(n)$ be the number of
ordered pairs $(a, b) \in A^2$ with $a + b = n$. Erdős Problem 943 asks whether
$r(n) = n^{o(1)}$. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
states this open problem as `Erdos943.erdos_943` in `FormalConjectures/ErdosProblems/943.lean`.
This file does not prove it.

This file proves a weaker bound without hypotheses. For every $\varepsilon > 0$ there is
$C > 0$ with $r(n) \le C n^{7/18 + \varepsilon}$ for all $n \ge 1$
(`sumRep_le_rpow_seven_eighteenths_of_one_le`). In asymptotic notation,
$r(n) = O(n^{7/18 + \varepsilon})$ (`sumRep_isBigO_rpow_seven_eighteenths`). The trivial bound
is $r(n) \ll n^{1/2}$, because there are $\ll n^{1/2}$ powerful numbers up to $n$.

The proof is elementary. It uses no Weil bound.

**Reduction to active pairs.** Every powerful $a \ge 1$ is uniquely $x^2 y^3$ with $y$
squarefree. So $r(n)$ is at most $2$ plus the number of solutions of
$x_1^2 y_1^3 + x_2^2 y_2^3 = n$ with $x_i \ge 1$ and $y_i$ squarefree. For a fixed pair
$(y_1, y_2)$ the equation is a positive definite binary quadratic equation. A divisor bound in
$\mathbb{Z}[\sqrt{-y_1^3 y_2^3}]$ gives $\ll_\varepsilon n^{\varepsilon}$ solutions
(`card_quadReps_le`). So it suffices to count the active pairs: the pairs $(y_1, y_2)$ with at
least one solution (`sumRep_le_of_card_activePairs_le`).

1. **The hyperbola split.** Let $B_0 = n^{1/6}$ and $B = n^{2/9}$. An active pair with
   $y_1 > B$ is determined by $(x_1, y_1)$, because $y_2$ is the squarefree cube part of
   $n - x_1^2 y_1^3$. Counted row by row, there are at most $2 \sqrt{n / B}$ such
   $(x_1, y_1)$. So at most $2 B_0 B + 4 \sqrt{n / B} \le 8 n^{7/18}$ active pairs lie
   outside the box $B_0 < y_1, y_2 \le B$ (`card_activePairs_sdiff_Ioc_le`,
   `card_largeReps_le_two_mul_sqrt`).
2. **The primitive divisor reduction.** A pair is active for $n$ iff it is $(g y_1', g y_2')$
   for some $d > 0$, some $g$ and some primitive pair $(y_1', y_2')$ of $n / (d^2 g^3)$, where
   $d^2 g^3 \mid n$ and $g$ is squarefree and coprime to $y_1' y_2'$. Primitive means that
   $\gcd(y_1', y_2') = 1$ and that there is a solution with $\gcd(x_1', x_2') = 1$
   (`mem_activePairs_iff_exists_primitive`). The count uses only the forward direction. Since
   $d$ and $g$ divide $n$, there are at most $d(n)^2$ pairs $(d, g)$. So a bound
   $\ll m^{\theta}$ for the primitive pairs gives $\ll_\varepsilon n^{\theta + \varepsilon}$
   active pairs (`card_activePairs_le_of_card_primitiveActivePairs_le`).
3. **The product trick.** A primitive pair in the box with $y_1 \le y_2 = c$ gives a primitive
   solution on the surface $y_2 = c$ with $x_1, x_2 \le X = n^{1/4}$ and $y_1 \le c$
   (`card_primitiveActivePairs_inter_Ioc_le`). Let $g = \gcd(c, n)$ and
   $m = c / \gcd(c, 30 n)$. Then $(x_1 / g, y_1)$ is a solution of
   $x^2 y^3 \equiv a \pmod{m^3}$ for a unit $a$, and it determines the solution
   (`exists_card_filter_primFibreReps_le_card_congReps`). The box is too small for the
   completion of Step 4. But if $(x, y)$ and $(x', y')$ are solutions, then $(x x', y y')$ is a
   solution of $u^2 v^3 \equiv a^2$ in the squared box. So the square of the count is at most a
   divisor bound times the count in the squared box (`card_congReps_sq_le`), and Step 4 applies
   to the squared box (`card_filter_primFibreReps_sq_le`).
4. **Finite Fourier completion modulo $c^3$.** Let $c$ be squarefree and coprime to $30$,
   and let $a$ be a unit modulo $c^3$. The box $[1, Y_1] \times [1, Y_2]$ contains
   $\ll d(c) (Y_1 Y_2 / c^3 + Y_1 / c^{3/2} + Y_2 / c^{1/2} + c^{3/2})$ solutions of
   $x^2 y^3 \equiv a \pmod{c^3}$ (`CompletionBound`, `completionBound_four`). The solutions
   modulo $c^3$ are the pairs $(t^3 a^{-1}, a t^{-2})$ for the units $t$. The proof majorizes
   the box by Fejér kernels, expands them in additive characters of `ZMod (c ^ 3)` and
   averages over $t \mapsto t (1 + c s)$. Since $c^3 = 0$, the phase is quadratic in $s$. The
   resulting Gauss sums are bounded by differencing.

**Assembly.** The sum of the bound of Step 3 over the surfaces $y_2 = c$ with
$B_0 < c \le B$ is $\ll n^{\varepsilon} (X B^{1/2} + B^{7/4})$
(`sum_card_filter_primFibreReps_le`). With Step 1 this gives $\ll n^{7/18 + \varepsilon}$
primitive pairs (`card_primitiveActivePairs_le_of_completionBound`): the terms $B_0 B$,
$\sqrt{n / B}$ and $B^{7/4}$ all equal $n^{7/18}$, and $X B^{1/2} = n^{13/36}$. Step 2 and the
reduction to active pairs then bound $r(n)$ (`sumRep_le_rpow_seven_eighteenths`).
-/

@[expose] public section

open AdditiveCombinatorics Nat Filter Finset Asymptotics

namespace Erdos943


/-! ## Reduction to active pairs -/

/-! ### Powerful numbers as $x^2 y^3$ -/

/-- A natural number is powerful iff it is $x^2 y^3$ with $y$ squarefree. This includes
$0 = 0^2 \cdot 1^3$. -/
lemma powerful_iff_exists_sq_mul_cube (a : ℕ) :
    Powerful a ↔ ∃ x y : ℕ, Squarefree y ∧ a = x ^ 2 * y ^ 3 := by
  constructor
  · intro h
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, 1, squarefree_one, by simp⟩
    obtain ⟨b, c, hbc, hc⟩ := exists_sq_mul_squarefree a
    have hb : b ≠ 0 := by
      rintro rfl
      exact ha (by simpa using hbc.symm)
    have hcb : c ∣ b := by
      rw [← Nat.factorization_le_iff_dvd hc.ne_zero hb]
      intro p
      by_cases hp : p.Prime
      · by_cases hpc : p ∣ c
        · have hpa : p ∈ a.primeFactors :=
            Nat.mem_primeFactors.2 ⟨hp, hbc ▸ Dvd.dvd.mul_left hpc _, ha⟩
          have h2 : p ^ 2 ∣ b ^ 2 * c := hbc ▸ h p hpa
          have hpb : p ∣ b := by
            by_contra hpb
            have hcop : (p ^ 2).Coprime (b ^ 2) :=
              Nat.Coprime.pow 2 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpb)
            have hpc2 : p * p ∣ c := by
              rw [← sq]
              exact hcop.dvd_of_dvd_mul_left h2
            exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hc p hpc2))
          calc c.factorization p ≤ 1 := hc.natFactorization_le_one p
            _ ≤ b.factorization p := (hp.dvd_iff_one_le_factorization hb).1 hpb
        · rw [Nat.factorization_eq_zero_of_not_dvd hpc]
          exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.zero_le _
    obtain ⟨x, rfl⟩ := hcb
    exact ⟨x, c, hc, by rw [← hbc]; ring⟩
  · rintro ⟨x, y, -, rfl⟩ p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    rcases (Nat.Prime.dvd_mul hp').1 (Nat.dvd_of_mem_primeFactors hp) with h | h
    · exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (hp'.dvd_of_dvd_pow h) 2) _
    · exact Dvd.dvd.mul_left ((pow_dvd_pow_of_dvd (hp'.dvd_of_dvd_pow h) 2).trans
        (pow_dvd_pow y (by norm_num))) _

/-- The decomposition $a = x^2 y^3$ with $y$ squarefree is unique for $a \ne 0$. -/
lemma sq_mul_cube_inj {x₁ y₁ x₂ y₂ : ℕ} (hy₁ : Squarefree y₁) (hy₂ : Squarefree y₂)
    (hx₁ : x₁ ≠ 0) (h : x₁ ^ 2 * y₁ ^ 3 = x₂ ^ 2 * y₂ ^ 3) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hy₁0 := hy₁.ne_zero
  have hy₂0 := hy₂.ne_zero
  have hx₂ : x₂ ≠ 0 := by
    rintro rfl
    have h0 : x₁ ^ 2 * y₁ ^ 3 ≠ 0 := by positivity
    exact h0 (by simpa using h)
  have hy : y₁ = y₂ := by
    refine Nat.eq_of_factorization_eq hy₁0 hy₂0 fun p => ?_
    have hf := congrArg (fun m => m.factorization p) h
    simp only [Nat.factorization_mul (pow_ne_zero 2 hx₁) (pow_ne_zero 3 hy₁0),
      Nat.factorization_mul (pow_ne_zero 2 hx₂) (pow_ne_zero 3 hy₂0), Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hf
    have h₁ := hy₁.natFactorization_le_one p
    have h₂ := hy₂.natFactorization_le_one p
    omega
  subst hy
  exact ⟨Nat.pow_left_injective two_ne_zero (Nat.eq_of_mul_eq_mul_right (by positivity) h), rfl⟩

/-- Solutions $((x_1, y_1), (x_2, y_2))$ of $x_1^2 y_1^3 + x_2^2 y_2^3 = n$ with $x_i \ge 1$
and $y_i$ squarefree. -/
def paramReps (n : ℕ) : Finset ((ℕ × ℕ) × ℕ × ℕ) :=
  ((Icc 1 n ×ˢ Icc 1 n) ×ˢ (Icc 1 n ×ˢ Icc 1 n)).filter fun p =>
    Squarefree p.1.2 ∧ Squarefree p.2.2 ∧ p.1.1 ^ 2 * p.1.2 ^ 3 + p.2.1 ^ 2 * p.2.2 ^ 3 = n

/-- The pairs $(0, n)$ and $(n, 0)$ contribute at most $2$. The other pairs inject into
`paramReps n` by `powerful_iff_exists_sq_mul_cube`. -/
lemma sumRep_le_card_paramReps_add_two (n : ℕ) :
    sumRep {n | Powerful n} n ≤ #(paramReps n) + 2 := by
  classical
  let f : (ℕ × ℕ) × ℕ × ℕ → ℕ × ℕ := fun p => (p.1.1 ^ 2 * p.1.2 ^ 3, p.2.1 ^ 2 * p.2.2 ^ 3)
  refine (sumRep_def _ n).trans_le ((card_le_card
    (t := (paramReps n).image f ∪ {(0, n), (n, 0)}) ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_le_two)))
  rintro ⟨a, b⟩ hab
  simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hab
  obtain ⟨hab, ha, hb⟩ := hab
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [← hab]
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [← hab]
  obtain ⟨x₁, y₁, hy₁, rfl⟩ := (powerful_iff_exists_sq_mul_cube a).1 ha
  obtain ⟨x₂, y₂, hy₂, rfl⟩ := (powerful_iff_exists_sq_mul_cube b).1 hb
  refine mem_union_left _ (mem_image.2 ⟨((x₁, y₁), (x₂, y₂)), ?_, rfl⟩)
  have hx₁ : 0 < x₁ := Nat.pos_of_ne_zero fun h0 => ha0 (by simp [h0])
  have hx₂ : 0 < x₂ := Nat.pos_of_ne_zero fun h0 => hb0 (by simp [h0])
  have hy₁0 : 0 < y₁ := Nat.pos_of_ne_zero hy₁.ne_zero
  have hy₂0 : 0 < y₂ := Nat.pos_of_ne_zero hy₂.ne_zero
  have h₁ : x₁ ≤ x₁ ^ 2 * y₁ ^ 3 :=
    (Nat.le_self_pow two_ne_zero x₁).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h₂ : y₁ ≤ x₁ ^ 2 * y₁ ^ 3 :=
    (Nat.le_self_pow three_ne_zero y₁).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h₃ : x₂ ≤ x₂ ^ 2 * y₂ ^ 3 :=
    (Nat.le_self_pow two_ne_zero x₂).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h₄ : y₂ ≤ x₂ ^ 2 * y₂ ^ 3 :=
    (Nat.le_self_pow three_ne_zero y₂).trans (Nat.le_mul_of_pos_left _ (by positivity))
  simp only [paramReps, mem_filter, mem_product, mem_Icc]
  exact ⟨⟨⟨⟨hx₁, by omega⟩, hy₁0, by omega⟩, ⟨hx₂, by omega⟩, hy₂0, by omega⟩, hy₁, hy₂, hab⟩

/-! ### Splitting over the pairs $(y_1, y_2)$ -/

/-- Pairs $(y_1, y_2)$ of squarefree numbers with $y_i^3 \le n$. -/
def cubePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun y =>
    Squarefree y.1 ∧ Squarefree y.2 ∧ y.1 ^ 3 ≤ n ∧ y.2 ^ 3 ≤ n

/-- Solutions $(x_1, x_2)$ of $a x_1^2 + b x_2^2 = n$ with $x_i \ge 1$. -/
def quadReps (a b n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun x => a * x.1 ^ 2 + b * x.2 ^ 2 = n

/-- `paramReps n` is the disjoint union of its fibres over `cubePairs n`. -/
lemma card_paramReps_eq_sum (n : ℕ) :
    #(paramReps n) = ∑ y ∈ cubePairs n, #(quadReps (y.1 ^ 3) (y.2 ^ 3) n) := by
  classical
  have hmaps : ∀ p ∈ paramReps n, (p.1.2, p.2.2) ∈ cubePairs n := by
    rintro ⟨⟨x₁, y₁⟩, x₂, y₂⟩ hp
    simp only [paramReps, cubePairs, mem_filter, mem_product, mem_Icc] at hp ⊢
    obtain ⟨⟨⟨⟨hx₁, -⟩, hy₁⟩, ⟨hx₂, -⟩, hy₂⟩, hs₁, hs₂, h⟩ := hp
    have h₁ : y₁ ^ 3 ≤ x₁ ^ 2 * y₁ ^ 3 := Nat.le_mul_of_pos_left _ (pow_pos hx₁ 2)
    have h₂ : y₂ ^ 3 ≤ x₂ ^ 2 * y₂ ^ 3 := Nat.le_mul_of_pos_left _ (pow_pos hx₂ 2)
    exact ⟨⟨hy₁, hy₂⟩, hs₁, hs₂, by omega, by omega⟩
  rw [card_eq_sum_card_fiberwise (f := fun p : (ℕ × ℕ) × ℕ × ℕ => (p.1.2, p.2.2)) hmaps]
  refine sum_congr rfl ?_
  rintro ⟨u, v⟩ hy
  refine card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
  · rintro ⟨⟨x₁, y₁⟩, x₂, y₂⟩ hp
    simp only [paramReps, quadReps, mem_filter, mem_product, mem_Icc, Prod.mk.injEq] at hp ⊢
    obtain ⟨⟨⟨⟨hx₁, -⟩, hx₂, -⟩, -, -, h⟩, rfl, rfl⟩ := hp
    exact ⟨⟨hx₁, hx₂⟩, by rw [← h]; ring⟩
  · rintro ⟨⟨x₁, y₁⟩, x₂, y₂⟩ hp ⟨⟨x₁', y₁'⟩, x₂', y₂'⟩ hp' h
    simp only [mem_filter, Prod.mk.injEq] at hp hp' h
    obtain ⟨-, rfl, rfl⟩ := hp
    obtain ⟨-, rfl, rfl⟩ := hp'
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · rintro ⟨x₁, x₂⟩ hx
    simp only [quadReps, cubePairs, mem_filter, mem_product, mem_Icc] at hx hy
    obtain ⟨⟨hx₁, hx₂⟩, h⟩ := hx
    obtain ⟨⟨hu, hv⟩, hsu, hsv, -, -⟩ := hy
    refine ⟨((x₁, u), (x₂, v)), mem_filter.2 ⟨?_, rfl⟩, rfl⟩
    simp only [paramReps, mem_filter, mem_product, mem_Icc]
    exact ⟨⟨⟨hx₁, hu⟩, hx₂, hv⟩, hsu, hsv, by rw [← h]; ring⟩

/-! ### The divisor bound for a fixed pair $(y_1, y_2)$

For fixed $(y_1, y_2)$ the equation $a x_1^2 + b x_2^2 = n$ with $a = y_1^3$, $b = y_2^3$ is
positive definite. Its solutions give elements of norm $a n$ in $\mathbb{Z}[\sqrt{-ab}]$, so
there are at most $6\, d(a n)$ of them. -/

/-- A positive definite norm form takes each value finitely often. -/
lemma finite_setOf_norm_eq (D : ℕ) (hD : 0 < D) (M : ℤ) :
    {z : ℤ√(-(D : ℤ)) | z.norm = M}.Finite := by
  refine Set.Finite.subset (((Set.finite_Icc (-M) M).prod (Set.finite_Icc (-M) M)).image
    fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : ℤ√(-(D : ℤ)))) ?_
  rintro ⟨x, y⟩ hz
  simp only [Set.mem_ofPred_eq, Zsqrtd.norm_def] at hz
  have hD' : (1 : ℤ) ≤ D := by exact_mod_cast hD
  have hy : y * y ≤ D * (y * y) := le_mul_of_one_le_left (mul_self_nonneg y) hD'
  have hx := mul_self_nonneg x
  refine ⟨(x, y), ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩
  · nlinarith [Int.le_self_sq (-x)]
  · nlinarith [Int.le_self_sq x]
  · nlinarith [Int.le_self_sq (-y)]
  · nlinarith [Int.le_self_sq y]

/-- The map $(x_1, x_2) \mapsto a x_1 + x_2 \sqrt{-ab}$ sends solutions of
$a x_1^2 + b x_2^2 = n$ injectively to elements of norm $a n$ in $\mathbb{Z}[\sqrt{-ab}]$. -/
lemma card_quadReps_le_ncard (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    #(quadReps a b n) ≤
      {z : ℤ√(-((a * b : ℕ) : ℤ)) | z.norm = ((a * n : ℕ) : ℤ)}.ncard := by
  rw [← Set.ncard_coe_finset (quadReps a b n)]
  refine Set.ncard_le_ncard_of_injOn
    (fun x : ℕ × ℕ => (⟨((a * x.1 : ℕ) : ℤ), (x.2 : ℤ)⟩ : ℤ√(-((a * b : ℕ) : ℤ)))) ?_ ?_
    (finite_setOf_norm_eq (a * b) (Nat.mul_pos ha hb) _)
  · rintro ⟨x₁, x₂⟩ hx
    simp only [quadReps, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hx
    simp only [Set.mem_ofPred_eq, Zsqrtd.norm_def, ← hx.2]
    push_cast
    ring
  · rintro ⟨x₁, x₂⟩ - ⟨x₁', x₂'⟩ - h
    simp only [Zsqrtd.ext_iff] at h
    have h₁ : a * x₁ = a * x₁' := by exact_mod_cast h.1
    have h₂ : x₂ = x₂' := by exact_mod_cast h.2
    rw [Nat.eq_of_mul_eq_mul_left ha h₁, h₂]

/-- The power of `p` to which two primitive solutions of `x ^ 2 + D * y ^ 2 = n` agree up to
conjugation, when `p ^ e ∣ n`. One factor is lost at `p = 2`. -/
def crossExp (p e : ℕ) : ℕ := if p = 2 then e - 1 else e

/-- Let $D$ be squarefree and let $(x, y)$, $(x', y')$ be primitive solutions of
$x^2 + D y^2 = n$. If $p^e \mid n$, then $p^{e'}$ divides $x y' - x' y$ or $x y' + x' y$,
where $e' = e$ for odd $p$ and $e' = e - 1$ for $p = 2$. -/
lemma prime_pow_dvd_cross_or {D : ℕ} (hD : Squarefree D) {n x y x' y' : ℤ}
    (hxy : IsCoprime x y) (hxy' : IsCoprime x' y')
    (h : x ^ 2 + D * y ^ 2 = n) (h' : x' ^ 2 + D * y' ^ 2 = n)
    {p : ℕ} (hp : p.Prime) {e : ℕ} (he : (p : ℤ) ^ e ∣ n) :
    (p : ℤ) ^ crossExp p e ∣ x * y' - x' * y ∨ (p : ℤ) ^ crossExp p e ∣ x * y' + x' * y := by
  have hpZ : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hUV : (p : ℤ) ^ e ∣ (x * y' - x' * y) * (x * y' + x' * y) := by
    have hid : (x * y' - x' * y) * (x * y' + x' * y) = n * (y' ^ 2 - y ^ 2) := by
      linear_combination y' ^ 2 * h - y ^ 2 * h'
    rw [hid]
    exact Dvd.dvd.mul_right he _
  have hsq : ∀ q : ℕ, (q : ℤ) ^ 2 ∣ (D : ℤ) → q = 1 := by
    intro q hq
    have hq' : q * q ∣ D := by
      rw [← sq]
      exact_mod_cast hq
    exact Nat.isUnit_iff.1 (hD q hq')
  rcases eq_or_ne p 2 with rfl | hp2
  · simp only [crossExp, ite_true, Nat.cast_ofNat] at he hUV ⊢
    rcases Nat.lt_or_ge e 2 with he2 | he2
    · left
      have he1 : e - 1 = 0 := by omega
      simp [he1]
    have h4 : (2 : ℤ) ^ 2 ∣ n := (pow_dvd_pow _ he2).trans he
    have key : ∀ {a b : ℤ}, IsCoprime a b → a ^ 2 + D * b ^ 2 = n → a % 2 = 1 ∧ b % 2 = 1 := by
      intro a b hab hn
      have ha : ¬ (2 : ℤ) ∣ a := by
        intro ha
        have hb : ¬ (2 : ℤ) ∣ b := fun hb => Int.prime_two.not_isUnit (hab.isUnit_of_dvd' ha hb)
        have hDb : (2 : ℤ) ^ 2 ∣ D * b ^ 2 := by
          have h1 : (2 : ℤ) ^ 2 ∣ n - a ^ 2 := dvd_sub h4 (pow_dvd_pow_of_dvd ha 2)
          rwa [← hn, add_sub_cancel_left] at h1
        have hD2 : ((2 : ℕ) : ℤ) ^ 2 ∣ (D : ℤ) := by
          simpa using Int.prime_two.pow_dvd_of_dvd_mul_right 2
            (fun hc => hb (Int.prime_two.dvd_of_dvd_pow hc)) hDb
        exact absurd (hsq 2 hD2) (by norm_num)
      have hb : ¬ (2 : ℤ) ∣ b := by
        intro hb
        have h1 : (2 : ℤ) ^ 2 ∣ n - D * b ^ 2 :=
          dvd_sub h4 (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hb 2) _)
        rw [← hn, add_sub_cancel_right] at h1
        exact ha (Int.prime_two.dvd_of_dvd_pow ((dvd_pow_self _ two_ne_zero).trans h1))
      omega
    obtain ⟨hx, hy⟩ := key hxy h
    obtain ⟨hx', hy'⟩ := key hxy' h'
    have hP : (x * y') % 2 = 1 := by simp [Int.mul_emod, hx, hy']
    have hQ : (x' * y) % 2 = 1 := by simp [Int.mul_emod, hx', hy]
    have h2e : (2 : ℤ) ^ e = 2 * 2 ^ (e - 1) := (mul_pow_sub_one (by omega) 2).symm
    have hcases : (x * y' - x' * y) % 4 = 2 ∨ (x * y' + x' * y) % 4 = 2 := by omega
    rcases hcases with hU | hV
    · right
      obtain ⟨U, hU₁⟩ : ∃ U, x * y' - x' * y = 2 * U := ⟨(x * y' - x' * y) / 2, by omega⟩
      have hUodd : ¬ (2 : ℤ) ∣ U := by omega
      rw [hU₁, h2e, mul_assoc] at hUV
      exact Int.prime_two.pow_dvd_of_dvd_mul_left _ hUodd
        ((mul_dvd_mul_iff_left two_ne_zero).1 hUV)
    · left
      obtain ⟨V, hV₁⟩ : ∃ V, x * y' + x' * y = 2 * V := ⟨(x * y' + x' * y) / 2, by omega⟩
      have hVodd : ¬ (2 : ℤ) ∣ V := by omega
      rw [hV₁, h2e, mul_left_comm, mul_dvd_mul_iff_left two_ne_zero] at hUV
      exact Int.prime_two.pow_dvd_of_dvd_mul_right _ hVodd hUV
  · simp only [crossExp, ite_eq_right hp2]
    by_cases hU : (p : ℤ) ∣ x * y' - x' * y
    · by_cases hV : (p : ℤ) ∣ x * y' + x' * y
      · left
        rcases Nat.eq_zero_or_pos e with rfl | he0
        · simp
        have hpn : (p : ℤ) ∣ n := (dvd_pow_self _ he0.ne').trans he
        have h2 : ¬ (p : ℤ) ∣ 2 := by
          intro h2
          have h2' : p ∣ 2 := by exact_mod_cast h2
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2')
        have hxy'd : (p : ℤ) ∣ x * y' := by
          have h3 : (p : ℤ) ∣ 2 * (x * y') := by
            have h4 := dvd_add hU hV
            rwa [show x * y' - x' * y + (x * y' + x' * y) = 2 * (x * y') by ring] at h4
          exact (hpZ.dvd_or_dvd h3).resolve_left h2
        have hy' : ¬ (p : ℤ) ∣ y' := by
          intro hy'
          have h3 : (p : ℤ) ∣ n - D * y' ^ 2 :=
            dvd_sub hpn (Dvd.dvd.mul_left (dvd_pow hy' two_ne_zero) _)
          rw [← h', add_sub_cancel_right] at h3
          exact hpZ.not_isUnit (hxy'.isUnit_of_dvd' (hpZ.dvd_of_dvd_pow h3) hy')
        have hx : (p : ℤ) ∣ x := (hpZ.dvd_or_dvd hxy'd).resolve_right hy'
        have hy : ¬ (p : ℤ) ∣ y := fun hy => hpZ.not_isUnit (hxy.isUnit_of_dvd' hx hy)
        have he1 : e = 1 := by
          by_contra hne
          have he2 : 2 ≤ e := by omega
          have hDy : (p : ℤ) ^ 2 ∣ D * y ^ 2 := by
            have h3 : (p : ℤ) ^ 2 ∣ n - x ^ 2 :=
              dvd_sub ((pow_dvd_pow _ he2).trans he) (pow_dvd_pow_of_dvd hx 2)
            rwa [← h, add_sub_cancel_left] at h3
          have hD2 : (p : ℤ) ^ 2 ∣ (D : ℤ) :=
            hpZ.pow_dvd_of_dvd_mul_right 2 (fun hc => hy (hpZ.dvd_of_dvd_pow hc)) hDy
          exact hp.one_lt.ne' (hsq p hD2)
        subst he1
        simpa using hU
      · left
        exact hpZ.pow_dvd_of_dvd_mul_right e hV hUV
    · right
      exact hpZ.pow_dvd_of_dvd_mul_left e hU hUV

/-- If `M` divides the cross products of `(x, y)` and `(x', y')` with `(a, v)`, and `v` is
invertible modulo `M`, then `M` divides the cross product of `(x, y)` and `(x', y')`. -/
lemma dvd_cross_trans {M x y x' y' a v : ℤ} (hv : IsCoprime M v)
    (h₁ : M ∣ x * v - a * y) (h₂ : M ∣ x' * v - a * y') : M ∣ x * y' - x' * y := by
  refine hv.dvd_of_dvd_mul_left ?_
  have hid : v * (x * y' - x' * y) = y' * (x * v - a * y) - y * (x' * v - a * y') := by ring
  rw [hid]
  exact dvd_sub (Dvd.dvd.mul_left h₁ _) (Dvd.dvd.mul_left h₂ _)

/-- Two primitive solutions on the same side of a third one agree modulo `p ^ crossExp p e`. -/
lemma prime_pow_dvd_cross_of_iff {D : ℕ} (hD : Squarefree D) {n x y x' y' a v : ℤ}
    (hxy : IsCoprime x y) (hxy' : IsCoprime x' y') (hav : IsCoprime a v)
    (h : x ^ 2 + D * y ^ 2 = n) (h' : x' ^ 2 + D * y' ^ 2 = n) (hw : a ^ 2 + D * v ^ 2 = n)
    {p : ℕ} (hp : p.Prime) {e : ℕ} (he : (p : ℤ) ^ e ∣ n)
    (hiff : (p : ℤ) ^ crossExp p e ∣ x * v - a * y ↔ (p : ℤ) ^ crossExp p e ∣ x' * v - a * y') :
    (p : ℤ) ^ crossExp p e ∣ x * y' - x' * y := by
  have hcop : IsCoprime ((p : ℤ) ^ crossExp p e) v := by
    rcases Nat.eq_zero_or_pos (crossExp p e) with h0 | h0
    · rw [h0, pow_zero]
      exact isCoprime_one_left
    · have he0 : e ≠ 0 := by
        rintro rfl
        simp [crossExp] at h0
      have hvn : IsCoprime v n := by
        have h1 : IsCoprime v (a ^ 2 + v * (D * v)) :=
          (hav.symm.pow_right (n := 2)).add_mul_left_right _
        rwa [show a ^ 2 + v * (D * v) = n by rw [← hw]; ring] at h1
      exact (hvn.symm.of_isCoprime_of_dvd_left ((dvd_pow_self _ he0).trans he)).pow_left
  by_cases h1 : (p : ℤ) ^ crossExp p e ∣ x * v - a * y
  · exact dvd_cross_trans hcop h1 (hiff.1 h1)
  · have h1' := (prime_pow_dvd_cross_or hD hxy hav h hw hp he).resolve_left h1
    have h2' := (prime_pow_dvd_cross_or hD hxy' hav h' hw hp he).resolve_left
      fun h2 => h1 (hiff.2 h2)
    refine dvd_cross_trans (a := a) (v := -v) hcop.neg_right ?_ ?_
    · rw [show x * -v - a * y = -(x * v + a * y) by ring]
      exact (dvd_neg).2 h1'
    · rw [show x' * -v - a * y' = -(x' * v + a * y') by ring]
      exact (dvd_neg).2 h2'

/-- If `p ^ crossExp p (n.factorization p)` divides `N` for every prime `p`, then
`n ∣ 2 * N`. -/
lemma natCast_dvd_two_mul {n : ℕ} (hn : n ≠ 0) {N : ℤ}
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ^ crossExp p (n.factorization p) ∣ N) : (n : ℤ) ∣ 2 * N := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  have hk' : k ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).1 hk
  refine (pow_dvd_pow p hk').trans (Int.natCast_dvd.1 ?_)
  have hN := h p hp
  rcases eq_or_ne p 2 with rfl | hp2
  · simp only [crossExp, ite_true, Nat.cast_ofNat, Nat.cast_pow] at hN ⊢
    rcases Nat.eq_zero_or_pos (Nat.factorization n 2) with h0 | h0
    · simp [h0]
    · rw [← mul_pow_sub_one h0.ne' 2]
      exact mul_dvd_mul_left 2 hN
  · simp only [crossExp, ite_eq_right hp2] at hN
    push_cast
    exact Dvd.dvd.mul_left hN 2

/-- The form $A^2 + D B^2$ with $D \ge 1$ represents $4$ at most $6$ times. -/
lemma card_sq_add_mul_sq_eq_four_le (D : ℕ) (hD : 0 < D) :
    #((Icc (-2 : ℤ) 2 ×ˢ Icc (-2 : ℤ) 2).filter
      fun t : ℤ × ℤ => t.1 ^ 2 + D * t.2 ^ 2 = 4) ≤ 6 := by
  obtain rfl | rfl | rfl | h4 : D = 1 ∨ D = 2 ∨ D = 3 ∨ 4 ≤ D := by omega
  · decide
  · decide
  · decide
  · refine (card_le_card (t := {(2, 0), (-2, 0), (0, 1), (0, -1)}) ?_).trans (by decide)
    rintro ⟨A, B⟩ ht
    simp only [mem_filter, mem_product, mem_Icc] at ht
    obtain ⟨⟨⟨hA₁, hA₂⟩, hB₁, hB₂⟩, h⟩ := ht
    have h4' : (4 : ℤ) ≤ D := by exact_mod_cast h4
    interval_cases A <;> interval_cases B <;> simp at h ⊢ <;> omega

/-- Fix a solution $(x_0, y_0)$ of $x^2 + D y^2 = m$. At most $6$ solutions $(x, y)$ satisfy
$m \mid 2 (x_0 y - x y_0)$. They are the products of $(x_0, y_0)$ with the elements
$(A + B \sqrt{-D}) / 2$ of norm $1$. -/
lemma card_le_six_of_dvd_cross {D m : ℕ} (hD : 0 < D) (hm : 0 < m) {x₀ y₀ : ℤ}
    (h₀ : x₀ ^ 2 + D * y₀ ^ 2 = m) (F : Finset (ℤ × ℤ))
    (hF : ∀ z ∈ F, z.1 ^ 2 + D * z.2 ^ 2 = m ∧ (m : ℤ) ∣ 2 * (x₀ * z.2 - z.1 * y₀)) :
    #F ≤ 6 := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hD' : (1 : ℤ) ≤ D := by exact_mod_cast hD
  have key : ∀ z ∈ F, ∃ A B : ℤ, 2 * (x₀ * z.1 + D * y₀ * z.2) = m * A ∧
      2 * (x₀ * z.2 - z.1 * y₀) = m * B ∧ A ^ 2 + D * B ^ 2 = 4 := by
    intro z hz
    obtain ⟨hz, B, hB⟩ := hF z hz
    have hsq : (2 * (x₀ * z.1 + D * y₀ * z.2)) ^ 2 = (m : ℤ) ^ 2 * (4 - D * B ^ 2) := by
      have hid : (2 * (x₀ * z.1 + D * y₀ * z.2)) ^ 2 + D * (2 * (x₀ * z.2 - z.1 * y₀)) ^ 2 =
          4 * (x₀ ^ 2 + D * y₀ ^ 2) * (z.1 ^ 2 + D * z.2 ^ 2) := by ring
      rw [h₀, hz, hB] at hid
      linear_combination hid
    obtain ⟨A, hA⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 (Dvd.intro _ hsq.symm)
    refine ⟨A, B, hA, hB, mul_left_cancel₀ (pow_ne_zero 2 hm') ?_⟩
    rw [hA] at hsq
    linear_combination hsq
  refine (card_le_card_of_injOn (fun z : ℤ × ℤ =>
    (2 * (x₀ * z.1 + D * y₀ * z.2) / (m : ℤ), 2 * (x₀ * z.2 - z.1 * y₀) / (m : ℤ))) ?_ ?_).trans
    (card_sq_add_mul_sq_eq_four_le D hD)
  · intro z hz
    obtain ⟨A, B, hA, hB, hAB⟩ := key z hz
    have hA2 : A ^ 2 ≤ 2 ^ 2 := by nlinarith [sq_nonneg B]
    have hB2 : B ^ 2 ≤ 2 ^ 2 := by nlinarith [sq_nonneg A, sq_nonneg B]
    have hA' := abs_le_of_sq_le_sq' hA2 (by norm_num)
    have hB' := abs_le_of_sq_le_sq' hB2 (by norm_num)
    simp only [Finset.mem_coe, mem_filter, mem_product, mem_Icc]
    rw [hA, hB, Int.mul_ediv_cancel_left _ hm', Int.mul_ediv_cancel_left _ hm']
    exact ⟨⟨hA', hB'⟩, hAB⟩
  · intro z hz z' hz' hzz'
    obtain ⟨A, B, hA, hB, -⟩ := key z hz
    obtain ⟨A', B', hA', hB', -⟩ := key z' hz'
    simp only [Prod.mk.injEq] at hzz'
    rw [hA, hB, hA', hB', Int.mul_ediv_cancel_left _ hm', Int.mul_ediv_cancel_left _ hm',
      Int.mul_ediv_cancel_left _ hm', Int.mul_ediv_cancel_left _ hm'] at hzz'
    obtain ⟨rfl, rfl⟩ := hzz'
    have h₁ : (m : ℤ) * (2 * (z.1 - z'.1)) = 0 := by
      linear_combination x₀ * hA - D * y₀ * hB - x₀ * hA' + D * y₀ * hB' - 2 * (z.1 - z'.1) * h₀
    have h₂ : (m : ℤ) * (2 * (z.2 - z'.2)) = 0 := by
      linear_combination y₀ * hA + x₀ * hB - y₀ * hA' - x₀ * hB' - 2 * (z.2 - z'.2) * h₀
    have h₁' := (mul_eq_zero.1 h₁).resolve_left hm'
    have h₂' := (mul_eq_zero.1 h₂).resolve_left hm'
    exact Prod.ext (by omega) (by omega)

/-- Every solution of $x^2 + D y^2 = m$ is a multiple of a primitive solution. -/
lemma exists_primitive_of_sq_add_eq {D m : ℕ} (hm : 0 < m) {x y : ℤ}
    (h : x ^ 2 + D * y ^ 2 = m) :
    ∃ (d n : ℕ) (x₁ y₁ : ℤ), d ≠ 0 ∧ n ≠ 0 ∧ m = d ^ 2 * n ∧ x = d * x₁ ∧ y = d * y₁ ∧
      IsCoprime x₁ y₁ ∧ x₁ ^ 2 + D * y₁ ^ 2 = n := by
  have hpos : 0 < Int.gcd x y := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 h0
    have h0' : (m : ℤ) = 0 := by rw [← h]; ring
    exact hm.ne' (by exact_mod_cast h0')
  obtain ⟨d, x₁, y₁, hd, hcop, rfl, rfl⟩ := Int.exists_gcd_one' hpos
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x₁ ^ 2 + D * y₁ ^ 2 by positivity)
  have hmn : m = d ^ 2 * n := by
    have h1 : (m : ℤ) = ((d ^ 2 * n : ℕ) : ℤ) := by
      push_cast
      rw [← hn, ← h]
      ring
    exact_mod_cast h1
  refine ⟨d, n, x₁, y₁, hd.ne', ?_, hmn, by ring, by ring,
    Int.isCoprime_iff_gcd_eq_one.2 hcop, hn⟩
  rintro rfl
  exact hm.ne' (by simpa using hmn)

/-- For squarefree $D$, a finite set of solutions of $x^2 + D y^2 = m$ has at most $6 d(m)$
elements. Each solution gets an exponent $a_p \in \{0, \dots, v_p(m)\}$ for every prime
$p \mid m$. Two solutions with the same exponents satisfy $m \mid 2 (x y' - x' y)$. -/
lemma card_le_six_mul_card_divisors {D m : ℕ} (hD : Squarefree D) (hm : 0 < m)
    (S : Finset (ℤ × ℤ)) (hS : ∀ z ∈ S, z.1 ^ 2 + D * z.2 ^ 2 = m) :
    #S ≤ 6 * #m.divisors := by
  classical
  have hD0 : 0 < D := Nat.pos_of_ne_zero hD.ne_zero
  choose! d n x₁ y₁ hd hn hmd hx hy hcop hnorm using
    fun z (hz : z ∈ S) => exists_primitive_of_sq_add_eq hm (hS z hz)
  -- A reference primitive solution for each value of `d`.
  have href : ∀ δ : ℕ, ∃ w : ℤ × ℤ, ∀ z ∈ S, d z = δ →
      IsCoprime w.1 w.2 ∧ w.1 ^ 2 + D * w.2 ^ 2 = n z := by
    intro δ
    by_cases hδ : ∃ z ∈ S, d z = δ
    · obtain ⟨z₀, hz₀, rfl⟩ := hδ
      refine ⟨(x₁ z₀, y₁ z₀), fun z hz hdz => ⟨hcop z₀ hz₀, ?_⟩⟩
      have h₁ := hmd z hz
      rw [hdz, hmd z₀ hz₀] at h₁
      rw [← Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero (hd z₀ hz₀)) 2) h₁]
      exact hnorm z₀ hz₀
    · exact ⟨(0, 0), fun z hz hdz => absurd ⟨z, hz, hdz⟩ hδ⟩
  choose w hw using href
  -- The side of the reference solution on which `z` lies at `p`.
  let σ : ℕ → ℤ × ℤ → Prop := fun p z =>
    (p : ℤ) ^ crossExp p ((n z).factorization p) ∣ x₁ z * (w (d z)).2 - (w (d z)).1 * y₁ z
  let Φ : ℤ × ℤ → (p : ℕ) → p ∈ m.primeFactors → ℕ := fun z p _ =>
    if σ p z then (d z).factorization p else m.factorization p - (d z).factorization p
  have hfac : ∀ z ∈ S, ∀ p,
      m.factorization p = 2 * (d z).factorization p + (n z).factorization p := by
    intro z hz p
    conv_lhs => rw [hmd z hz]
    rw [Nat.factorization_mul (pow_ne_zero 2 (hd z hz)) (hn z hz), Nat.factorization_pow]
    simp
  have hσ : ∀ z p, ¬ σ p z → (n z).factorization p ≠ 0 := by
    intro z p hs h0
    exact hs (by simp [σ, h0, crossExp])
  have hzero : ∀ z ∈ S, ∀ p ∉ m.primeFactors,
      (d z).factorization p = 0 ∧ (n z).factorization p = 0 := by
    intro z hz p hp
    have h0 : m.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    have h₁ := hfac z hz p
    omega
  have hkey : ∀ z ∈ S, ∀ z' ∈ S, Φ z = Φ z' → (m : ℤ) ∣ 2 * (z.1 * z'.2 - z'.1 * z.2) := by
    intro z hz z' hz' hΦ
    have hdec : ∀ p ∈ m.primeFactors,
        (d z).factorization p = (d z').factorization p ∧ (σ p z ↔ σ p z') := by
      intro p hp
      have h₁ : (if σ p z then (d z).factorization p else m.factorization p - (d z).factorization p)
          = if σ p z' then (d z').factorization p
            else m.factorization p - (d z').factorization p := congrFun (congrFun hΦ p) hp
      have h₂ := hfac z hz p
      have h₃ := hfac z' hz' p
      by_cases hs : σ p z <;> by_cases hs' : σ p z'
      · rw [ite_eq_left hs, ite_eq_left hs'] at h₁
        exact ⟨h₁, iff_of_true hs hs'⟩
      · rw [ite_eq_left hs, ite_eq_right hs'] at h₁
        have := hσ z' p hs'
        omega
      · rw [ite_eq_right hs, ite_eq_left hs'] at h₁
        have := hσ z p hs
        omega
      · rw [ite_eq_right hs, ite_eq_right hs'] at h₁
        exact ⟨by omega, iff_of_false hs hs'⟩
    have hdd : d z = d z' := by
      refine Nat.eq_of_factorization_eq (hd z hz) (hd z' hz') fun p => ?_
      by_cases hp : p ∈ m.primeFactors
      · exact (hdec p hp).1
      · rw [(hzero z hz p hp).1, (hzero z' hz' p hp).1]
    have hnn : n z = n z' := by
      have h₁ := hmd z hz
      rw [hdd, hmd z' hz'] at h₁
      exact (Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero (hd z' hz')) 2) h₁).symm
    obtain ⟨hw₁, hw₂⟩ := hw (d z) z hz rfl
    have hall : ∀ p : ℕ, p.Prime →
        (p : ℤ) ^ crossExp p ((n z).factorization p) ∣ x₁ z * y₁ z' - x₁ z' * y₁ z := by
      intro p hp
      refine prime_pow_dvd_cross_of_iff hD (hcop z hz) (hcop z' hz') hw₁ (hnorm z hz)
        ((hnorm z' hz').trans (by rw [hnn])) hw₂ hp
        (by exact_mod_cast Nat.ordProj_dvd (n z) p) ?_
      by_cases hpm : p ∈ m.primeFactors
      · have h₁ : σ p z ↔ σ p z' := (hdec p hpm).2
        simp only [σ] at h₁
        rwa [← hdd, ← hnn] at h₁
      · simp [(hzero z hz p hpm).2, crossExp]
    obtain ⟨c, hc⟩ := natCast_dvd_two_mul (hn z hz) hall
    refine ⟨c, ?_⟩
    rw [hx z hz, hy z hz, hx z' hz', hy z' hz', ← hdd, hmd z hz]
    push_cast
    linear_combination (d z : ℤ) ^ 2 * hc
  have hmaps : ∀ z ∈ S, Φ z ∈ m.primeFactors.pi fun p => range (m.factorization p + 1) := by
    intro z hz
    refine Finset.mem_pi.2 fun p hp => mem_range.2 ?_
    have h₁ := hfac z hz p
    simp only [Φ]
    split_ifs <;> omega
  refine (card_le_mul_card_image_of_maps_to hmaps 6 fun a _ => ?_).trans_eq ?_
  · rcases (S.filter fun z => Φ z = a).eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
    · simp [he]
    · rw [mem_filter] at hz₀
      refine card_le_six_of_dvd_cross hD0 hm (hS z₀ hz₀.1) _ fun z hz => ?_
      rw [mem_filter] at hz
      exact ⟨hS z hz.1, hkey z₀ hz₀.1 z hz.1 (hz₀.2.trans hz.2.symm)⟩
  · rw [Finset.card_pi, Nat.card_divisors hm.ne']
    simp

/-- Divisor bound in an imaginary quadratic order: $x^2 + D y^2 = m$ has at most $6 d(m)$
integer solutions. Write $D = b^2 a$ with $a$ squarefree. Then $(x, y) \mapsto (x, b y)$ maps
the solutions injectively to solutions of $x^2 + a y^2 = m$, and
`card_le_six_mul_card_divisors` applies. -/
lemma ncard_norm_eq_le (D m : ℕ) (hD : 0 < D) (hm : 0 < m) :
    {z : ℤ√(-(D : ℤ)) | z.norm = (m : ℤ)}.ncard ≤ 6 * #m.divisors := by
  classical
  have hfin := finite_setOf_norm_eq D hD m
  obtain ⟨b, a, rfl, ha⟩ := exists_sq_mul_squarefree D
  have hb : (b : ℤ) ≠ 0 := by
    rintro hb
    simp [Int.natCast_eq_zero.1 hb] at hD
  have hinj : Function.Injective fun z : ℤ√(-((b ^ 2 * a : ℕ) : ℤ)) => (z.re, (b : ℤ) * z.im) := by
    intro z z' hzz'
    simp only [Prod.mk.injEq] at hzz'
    exact Zsqrtd.ext hzz'.1 (mul_left_cancel₀ hb hzz'.2)
  rw [Set.ncard_eq_toFinset_card _ hfin, ← card_image_of_injective _ hinj]
  refine card_le_six_mul_card_divisors ha hm _ fun u hu => ?_
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hu
  have hz' : z.norm = m := by simpa using hz
  rw [Zsqrtd.norm_def] at hz'
  push_cast at hz' ⊢
  linear_combination hz'

/-- The divisor bound $d(m) \ll_\varepsilon m^{\varepsilon}$. -/
lemma card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ m : ℕ, (#m.divisors : ℝ) ≤ C * (m : ℝ) ^ ε := by
  set t : ℝ := (2 : ℝ) ^ ε
  have ht1 : 1 < t := Real.one_lt_rpow one_lt_two hε
  set c : ℝ := max 1 (1 / (t - 1))
  have hc1 : 1 ≤ c := le_max_left _ _
  have hct : 1 ≤ c * (t - 1) := by
    have h₁ : 1 / (t - 1) ≤ c := le_max_right _ _
    have h₂ : 0 < t - 1 := sub_pos.2 ht1
    calc 1 = 1 / (t - 1) * (t - 1) := by field_simp
      _ ≤ c * (t - 1) := by gcongr
  set N : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  -- Every prime power satisfies `k + 1 ≤ c * p ^ (k * ε)`.
  have hsmall : ∀ p : ℕ, p.Prime → ∀ k : ℕ, (k + 1 : ℝ) ≤ c * ((p : ℝ) ^ ε) ^ k := by
    intro p hp k
    have hpt : t ≤ (p : ℝ) ^ ε :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) hε.le
    have hb : 1 + (k : ℝ) * (t - 1) ≤ t ^ k := by
      simpa using one_add_mul_le_pow (show (-2 : ℝ) ≤ t - 1 by linarith) k
    have hk := mul_le_mul_of_nonneg_left hct (Nat.cast_nonneg k)
    calc (k + 1 : ℝ) ≤ c * (1 + k * (t - 1)) := by nlinarith
      _ ≤ c * t ^ k := by gcongr
      _ ≤ c * ((p : ℝ) ^ ε) ^ k := by gcongr
  -- Primes `p ≥ N` satisfy `k + 1 ≤ p ^ (k * ε)`.
  have hlarge : ∀ p : ℕ, N ≤ p → ∀ k : ℕ, (k + 1 : ℝ) ≤ ((p : ℝ) ^ ε) ^ k := by
    intro p hp k
    have h₁ : (2 : ℝ) ^ (1 / ε) ≤ p := Nat.ceil_le.1 hp
    have h₂ : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) h₁ hε.le
    calc (k + 1 : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
      _ ≤ ((p : ℝ) ^ ε) ^ k := by gcongr
  have hmain : ∀ m : ℕ,
      (#m.divisors : ℝ) ≤ c ^ #(m.primeFactors.filter (· < N)) * (m : ℝ) ^ ε := by
    intro m
    induction m using Nat.recOnPosPrimePosCoprime with
    | prime_pow p k hp hk =>
      have hcard : #(p ^ k).divisors = k + 1 := by simp [Nat.divisors_prime_pow hp]
      have hq : ((p ^ k : ℕ) : ℝ) ^ ε = ((p : ℝ) ^ ε) ^ k := by
        push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_mul p.cast_nonneg, mul_comm,
          Real.rpow_mul p.cast_nonneg, Real.rpow_natCast]
      rw [hcard, hq, Nat.primeFactors_prime_pow hk.ne' hp, filter_singleton]
      push_cast
      split_ifs with hpN
      · simpa using hsmall p hp k
      · simpa using hlarge p (not_lt.1 hpN) k
    | zero => simp [Real.zero_rpow hε.ne']
    | one => simp
    | coprime a b _ _ hab iha ihb =>
      rw [hab.card_divisors_mul, hab.primeFactors_mul, filter_union,
        card_union_of_disjoint (disjoint_filter_filter hab.disjoint_primeFactors), pow_add]
      push_cast
      rw [Real.mul_rpow a.cast_nonneg b.cast_nonneg]
      calc (#a.divisors : ℝ) * #b.divisors
          ≤ (c ^ #(a.primeFactors.filter (· < N)) * (a : ℝ) ^ ε) *
            (c ^ #(b.primeFactors.filter (· < N)) * (b : ℝ) ^ ε) := by gcongr
        _ = _ := by ring
  refine ⟨c ^ N, fun m => (hmain m).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc1 ?_) (by positivity))⟩
  calc #(m.primeFactors.filter (· < N)) ≤ #(range N) :=
        card_le_card fun p hp => mem_range.2 (mem_filter.1 hp).2
    _ = N := card_range N

/-- Uniformly in $1 \le a \le n$ and $b \ge 1$, the equation $a x_1^2 + b x_2^2 = n$ has
$\ll_\varepsilon n^{\varepsilon}$ solutions. -/
lemma card_quadReps_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ a b n : ℕ, 0 < a → 0 < b → a ≤ n →
      (#(quadReps a b n) : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC⟩ := card_divisors_le_rpow (half_pos hε)
  refine ⟨6 * max C 0, fun a b n ha hb han => ?_⟩
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h₁ : (#(quadReps a b n) : ℝ) ≤ 6 * #(a * n).divisors := by
    exact_mod_cast (card_quadReps_le_ncard a b n ha hb).trans
      (ncard_norm_eq_le _ _ (Nat.mul_pos ha hb) (Nat.mul_pos ha (ha.trans_le han)))
  have h₂ : ((a * n : ℕ) : ℝ) ^ (ε / 2) ≤ (n : ℝ) ^ ε := by
    calc ((a * n : ℕ) : ℝ) ^ (ε / 2) ≤ ((n : ℝ) ^ 2) ^ (ε / 2) := by
          gcongr
          rw [sq]
          exact_mod_cast Nat.mul_le_mul_right n han
      _ = (n : ℝ) ^ ε := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
          congr 1
          ring
  calc (#(quadReps a b n) : ℝ) ≤ 6 * #(a * n).divisors := h₁
    _ ≤ 6 * (max C 0 * ((a * n : ℕ) : ℝ) ^ (ε / 2)) := by
        gcongr
        exact (hC _).trans (by gcongr; exact le_max_left _ _)
    _ ≤ 6 * max C 0 * (n : ℝ) ^ ε := by
        rw [mul_assoc]
        gcongr

/-- Every pair in `cubePairs n` satisfies the hypotheses of `card_quadReps_le`. -/
lemma sum_card_quadReps_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (s : Finset (ℕ × ℕ)), s ⊆ cubePairs n →
      (∑ y ∈ s, (#(quadReps (y.1 ^ 3) (y.2 ^ 3) n) : ℝ)) ≤ #s * (C * (n : ℝ) ^ ε) := by
  obtain ⟨C, hC⟩ := card_quadReps_le hε
  refine ⟨max C 0, le_max_right _ _, fun n s hs => ?_⟩
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun y hy => ?_
  have hy := hs hy
  simp only [cubePairs, mem_filter, mem_product, mem_Icc] at hy
  obtain ⟨⟨⟨hy₁, -⟩, hy₂, -⟩, -, -, hn, -⟩ := hy
  exact (hC _ _ _ (by positivity) (by positivity) hn).trans (by gcongr; exact le_max_left _ _)

/-! ### Active pairs -/

/-- The pairs $(y_1, y_2)$ for which $y_1^3 x_1^2 + y_2^3 x_2^2 = n$ has a solution. -/
def activePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (cubePairs n).filter fun y => (quadReps (y.1 ^ 3) (y.2 ^ 3) n).Nonempty

/-- Only the active pairs contribute to `paramReps n`. -/
lemma card_paramReps_eq_sum_activePairs (n : ℕ) :
    #(paramReps n) = ∑ y ∈ activePairs n, #(quadReps (y.1 ^ 3) (y.2 ^ 3) n) := by
  rw [card_paramReps_eq_sum, activePairs, sum_filter_of_ne]
  exact fun _ _ h => card_ne_zero.mp h

/-- A solution with $x_i, y_i \ge 1$ lies in `quadReps`. -/
lemma mem_quadReps_of_eq {n x₁ x₂ y₁ y₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hy₁ : 0 < y₁)
    (hy₂ : 0 < y₂) (h : x₁ ^ 2 * y₁ ^ 3 + x₂ ^ 2 * y₂ ^ 3 = n) :
    (x₁, x₂) ∈ quadReps (y₁ ^ 3) (y₂ ^ 3) n := by
  have h₁ : x₁ ≤ x₁ ^ 2 * y₁ ^ 3 :=
    (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h₂ : x₂ ≤ x₂ ^ 2 * y₂ ^ 3 :=
    (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  simp only [quadReps, mem_filter, mem_product, mem_Icc]
  exact ⟨⟨⟨hx₁, by omega⟩, hx₂, by omega⟩, by rw [← h]; ring⟩

/-- A pair is active iff it consists of squarefree numbers and has a solution
$(x_1, x_2)$. -/
lemma mem_activePairs {n : ℕ} {y : ℕ × ℕ} : y ∈ activePairs n ↔ Squarefree y.1 ∧ Squarefree y.2 ∧
    ∃ x₁ x₂ : ℕ, 0 < x₁ ∧ 0 < x₂ ∧ x₁ ^ 2 * y.1 ^ 3 + x₂ ^ 2 * y.2 ^ 3 = n := by
  constructor
  · intro hy
    obtain ⟨hc, x, hx⟩ := mem_filter.1 hy
    simp only [cubePairs, quadReps, mem_filter, mem_product, mem_Icc] at hc hx
    exact ⟨hc.2.1, hc.2.2.1, x.1, x.2, hx.1.1.1, hx.1.2.1, by rw [← hx.2]; ring⟩
  · rintro ⟨hs₁, hs₂, x₁, x₂, hx₁, hx₂, h⟩
    have hy₁ : 0 < y.1 := Nat.pos_of_ne_zero hs₁.ne_zero
    have hy₂ : 0 < y.2 := Nat.pos_of_ne_zero hs₂.ne_zero
    have h₁ : y.1 ≤ y.1 ^ 3 := Nat.le_self_pow three_ne_zero _
    have h₂ : y.2 ≤ y.2 ^ 3 := Nat.le_self_pow three_ne_zero _
    have h₃ : y.1 ^ 3 ≤ x₁ ^ 2 * y.1 ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
    have h₄ : y.2 ^ 3 ≤ x₂ ^ 2 * y.2 ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
    refine mem_filter.2 ⟨?_, _, mem_quadReps_of_eq hx₁ hx₂ hy₁ hy₂ h⟩
    simp only [cubePairs, mem_filter, mem_product, mem_Icc]
    exact ⟨⟨⟨hy₁, by omega⟩, hy₂, by omega⟩, hs₁, hs₂, by omega, by omega⟩

/-- `activePairs n` is symmetric in $(y_1, y_2)$. -/
lemma swap_mem_activePairs {n : ℕ} {y : ℕ × ℕ} (hy : y ∈ activePairs n) :
    y.swap ∈ activePairs n := by
  obtain ⟨hs₁, hs₂, x₁, x₂, hx₁, hx₂, h⟩ := mem_activePairs.1 hy
  exact mem_activePairs.2 ⟨hs₂, hs₁, x₂, x₁, hx₂, hx₁, (add_comm _ _).trans h⟩

/-- The divisor bound for a fixed pair (`sum_card_quadReps_le`) turns a bound
$K n^{\theta}$ for the number of active pairs into the bound
$r(n) \ll_\varepsilon n^{\theta + \varepsilon}$. -/
theorem sumRep_le_of_card_activePairs_le {θ K : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ n : ℕ, (#(activePairs n) : ℝ) ≤ K * (n : ℝ) ^ θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, (sumRep {n | Powerful n} n : ℝ) ≤ C * (n : ℝ) ^ (θ + ε) + 2 := by
  obtain ⟨C, hC0, hC⟩ := sum_card_quadReps_le hε
  refine ⟨K * C, fun n => ?_⟩
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  calc (sumRep {n | Powerful n} n : ℝ) ≤ #(paramReps n) + 2 := by
        exact_mod_cast sumRep_le_card_paramReps_add_two n
    _ ≤ #(activePairs n) * (C * (n : ℝ) ^ ε) + 2 := by
        rw [card_paramReps_eq_sum_activePairs]
        push_cast
        gcongr
        exact hC n _ (filter_subset _ _)
    _ ≤ K * (n : ℝ) ^ θ * (C * (n : ℝ) ^ ε) + 2 := by
        gcongr
        exact h n
    _ = K * C * (n : ℝ) ^ (θ + ε) + 2 := by
        rw [Real.rpow_add' hn (by positivity)]
        ring

/-! ## Step 1: the hyperbola split

An active pair with $y_1 > B$ is determined by $(x_1, y_1)$. Counting these $(x_1, y_1)$ row
by row shows that few active pairs lie outside a box $B_0 < y_1, y_2 \le B$. -/

/-- Pairs $(x, y)$ with $x \ge 1$, $y > B$ and $x^2 y^3 \le n$. -/
def largeReps (n B : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Ioc B n).filter fun p => p.1 ^ 2 * p.2 ^ 3 ≤ n

/-- An active pair $(y_1, y_2)$ with $y_1 > B$ is determined by $y_1$ and $x_1$, where
$(x_1, x_2)$ is any solution: $y_2$ is the squarefree cube part of $n - x_1^2 y_1^3$. -/
lemma card_filter_lt_fst_le (n B : ℕ) :
    #((activePairs n).filter fun y => B < y.1) ≤ #(largeReps n B) := by
  classical
  have hex : ∀ y ∈ activePairs n, ∃ x₁ x₂ : ℕ, 0 < x₁ ∧ 0 < x₂ ∧
      x₁ ^ 2 * y.1 ^ 3 + x₂ ^ 2 * y.2 ^ 3 = n :=
    fun y hy => (mem_activePairs.1 hy).2.2
  choose! g₁ g₂ hg₁ hg₂ hg using hex
  refine card_le_card_of_injOn (fun y : ℕ × ℕ => (g₁ y, y.1)) ?_ ?_
  · intro y hy
    obtain ⟨hy, hB⟩ := mem_filter.1 hy
    have h := hg y hy
    have hx := hg₁ y hy
    have hy₁ : 0 < y.1 := Nat.pos_of_ne_zero (mem_activePairs.1 hy).1.ne_zero
    have h₁ : g₁ y ≤ g₁ y ^ 2 * y.1 ^ 3 :=
      (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have h₂ : y.1 ≤ g₁ y ^ 2 * y.1 ^ 3 :=
      (Nat.le_self_pow three_ne_zero _).trans (Nat.le_mul_of_pos_left _ (by positivity))
    simp only [largeReps, coe_filter, mem_product, mem_Icc, mem_Ioc, Set.mem_ofPred_eq]
    exact ⟨⟨⟨hx, by omega⟩, hB, by omega⟩, by omega⟩
  · intro y hy y' hy' h
    obtain ⟨hy, -⟩ := mem_filter.1 hy
    obtain ⟨hy', -⟩ := mem_filter.1 hy'
    obtain ⟨-, hs, -⟩ := mem_activePairs.1 hy
    obtain ⟨-, hs', -⟩ := mem_activePairs.1 hy'
    simp only [Prod.mk.injEq] at h
    have e := hg y hy
    have e' := hg y' hy'
    rw [h.1, h.2] at e
    have e₂ : g₂ y ^ 2 * y.2 ^ 3 = g₂ y' ^ 2 * y'.2 ^ 3 := by omega
    exact Prod.ext h.2 (sq_mul_cube_inj hs hs' (hg₂ y hy).ne' e₂).2

/-- The same bound for the active pairs with $y_2 > B$, by symmetry. -/
lemma card_filter_lt_snd_le (n B : ℕ) :
    #((activePairs n).filter fun y => B < y.2) ≤ #(largeReps n B) := by
  refine (card_le_card_of_injOn Prod.swap (fun y hy => ?_) Prod.swap_injective.injOn).trans
    (card_filter_lt_fst_le n B)
  obtain ⟨hy, hB⟩ := mem_filter.1 hy
  exact mem_filter.2 ⟨swap_mem_activePairs hy, hB⟩

/-- Counting `largeReps n B` by rows: each $y$ has at most $\sqrt{n / y^3}$ values of $x$. -/
lemma card_largeReps_le_sum (n B : ℕ) :
    #(largeReps n B) ≤ ∑ y ∈ Ioc B n, Nat.sqrt (n / y ^ 3) := by
  rw [largeReps, card_filter, sum_product_right]
  refine sum_le_sum fun y hy => ?_
  rw [← card_filter]
  have hy0 : 0 < y := (Nat.zero_le B).trans_lt (mem_Ioc.1 hy).1
  refine (card_le_card (t := Icc 1 (Nat.sqrt (n / y ^ 3))) fun x hx => ?_).trans_eq (by simp)
  simp only [mem_filter, mem_Icc] at hx ⊢
  exact ⟨hx.1.1, Nat.le_sqrt'.2 ((Nat.le_div_iff_mul_le (by positivity)).2 hx.2)⟩

/-- A telescoping bound for $\sum_{B < y \le M} y^{-3/2}$. -/
lemma sum_Ioc_inv_mul_sqrt_le {B : ℕ} (hB : 0 < B) (M : ℕ) :
    ∑ y ∈ Ioc B M, 1 / ((y : ℝ) * √(y : ℝ)) ≤ 2 / √(B : ℝ) := by
  rcases le_total M B with hMB | hBM
  · rw [Ioc_eq_empty_of_le hMB, sum_empty]
    positivity
  suffices h : ∑ y ∈ Ioc B M, 1 / ((y : ℝ) * √(y : ℝ)) ≤ 2 / √(B : ℝ) - 2 / √(M : ℝ) from
    h.trans (sub_le_self _ (by positivity))
  induction M, hBM using Nat.le_induction with
  | base => simp
  | succ M hBM ih =>
    have hM : (0 : ℝ) < M := by exact_mod_cast hB.trans_le hBM
    obtain ⟨a, ha, ha2⟩ : ∃ a : ℝ, 0 < a ∧ (M : ℝ) = a ^ 2 :=
      ⟨√(M : ℝ), Real.sqrt_pos.2 hM, (Real.sq_sqrt hM.le).symm⟩
    obtain ⟨b, hb, hb2⟩ : ∃ b : ℝ, 0 < b ∧ (M : ℝ) + 1 = b ^ 2 :=
      ⟨√((M : ℝ) + 1), Real.sqrt_pos.2 (by positivity), (Real.sq_sqrt (by positivity)).symm⟩
    have key : 1 / (b ^ 2 * b) ≤ 2 / a - 2 / b := by
      rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      have e : a * b * b ^ 2 = a * b * (a ^ 2 + 1) := by rw [← hb2, ha2]
      nlinarith [mul_nonneg hb.le (mul_nonneg (sq_nonneg (b - a)) (by positivity : 0 ≤ 2 * b + a))]
    rw [sum_Ioc_succ_top hBM]
    push_cast
    rw [hb2, Real.sqrt_sq hb.le]
    rw [ha2, Real.sqrt_sq ha.le] at ih
    linarith

/-- The row bound: `largeReps n B` has at most $2 \sqrt{n / B}$ elements. -/
lemma card_largeReps_le_two_mul_sqrt (n : ℕ) {B : ℕ} (hB : 0 < B) :
    (#(largeReps n B) : ℝ) ≤ 2 * √((n : ℝ) / B) := by
  have hterm : ∀ y : ℕ,
      (Nat.sqrt (n / y ^ 3) : ℝ) ≤ √(n : ℝ) * (1 / ((y : ℝ) * √(y : ℝ))) := by
    intro y
    calc (Nat.sqrt (n / y ^ 3) : ℝ) ≤ √((n / y ^ 3 : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
      _ ≤ √((n : ℝ) / (y : ℝ) ^ 3) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.cast_div_le)
      _ = √(n : ℝ) * (1 / ((y : ℝ) * √(y : ℝ))) := by
          rw [Real.sqrt_div n.cast_nonneg, show (y : ℝ) ^ 3 = (y : ℝ) ^ 2 * y by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq y.cast_nonneg, mul_one_div]
  calc (#(largeReps n B) : ℝ) ≤ ∑ y ∈ Ioc B n, (Nat.sqrt (n / y ^ 3) : ℝ) := by
        exact_mod_cast card_largeReps_le_sum n B
    _ ≤ ∑ y ∈ Ioc B n, √(n : ℝ) * (1 / ((y : ℝ) * √(y : ℝ))) :=
        sum_le_sum fun y _ => hterm y
    _ = √(n : ℝ) * ∑ y ∈ Ioc B n, 1 / ((y : ℝ) * √(y : ℝ)) := (mul_sum _ _ _).symm
    _ ≤ √(n : ℝ) * (2 / √(B : ℝ)) := by
        gcongr
        exact sum_Ioc_inv_mul_sqrt_le hB n
    _ = 2 * √((n : ℝ) / B) := by
        rw [Real.sqrt_div n.cast_nonneg]
        ring

/-- **Localisation.** At most $2 B_0 B + 2\,\#\{(x, y) : y > B,\ x^2 y^3 \le n\}$ active pairs
lie outside the box $B_0 < y_1, y_2 \le B$. -/
theorem card_activePairs_sdiff_Ioc_le (n B₀ B : ℕ) :
    #(activePairs n \ Ioc B₀ B ×ˢ Ioc B₀ B) ≤ 2 * (B₀ * B) + 2 * #(largeReps n B) := by
  have hsub : activePairs n \ Ioc B₀ B ×ˢ Ioc B₀ B ⊆
      Icc 1 B₀ ×ˢ Icc 1 B ∪ Icc 1 B ×ˢ Icc 1 B₀ ∪
        ((activePairs n).filter (fun y => B < y.1) ∪ (activePairs n).filter fun y => B < y.2) := by
    intro y hy
    obtain ⟨hy, hbox⟩ := mem_sdiff.1 hy
    obtain ⟨hs₁, hs₂, -⟩ := mem_activePairs.1 hy
    have h₁ : 0 < y.1 := Nat.pos_of_ne_zero hs₁.ne_zero
    have h₂ : 0 < y.2 := Nat.pos_of_ne_zero hs₂.ne_zero
    by_cases hB₁ : B < y.1
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hy, hB₁⟩))
    by_cases hB₂ : B < y.2
    · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hy, hB₂⟩))
    refine mem_union_left _ ?_
    by_cases h₀ : y.1 ≤ B₀
    · exact mem_union_left _ (mem_product.2
        ⟨mem_Icc.2 ⟨h₁, h₀⟩, mem_Icc.2 ⟨h₂, not_lt.1 hB₂⟩⟩)
    · have h₀' : y.2 ≤ B₀ := by
        by_contra h
        exact hbox (mem_product.2 ⟨mem_Ioc.2 ⟨not_le.1 h₀, not_lt.1 hB₁⟩,
          mem_Ioc.2 ⟨not_le.1 h, not_lt.1 hB₂⟩⟩)
      exact mem_union_right _ (mem_product.2
        ⟨mem_Icc.2 ⟨h₁, not_lt.1 hB₁⟩, mem_Icc.2 ⟨h₂, h₀'⟩⟩)
  have h₁ := card_filter_lt_fst_le n B
  have h₂ := card_filter_lt_snd_le n B
  have h₃ : #(Icc 1 B₀ ×ˢ Icc 1 B) = B₀ * B := by simp
  have h₄ : #(Icc 1 B ×ˢ Icc 1 B₀) = B₀ * B := by simp [mul_comm]
  have h₅ := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  omega

/-! ## Step 2: the primitive divisor reduction

Every active pair comes from a primitive pair of a divisor of $n$. There are at most $d(n)^2$
such divisors, so it suffices to count primitive pairs. -/

/-- The active pairs $(y_1, y_2)$ with $\gcd(y_1, y_2) = 1$ that have a solution $(x_1, x_2)$
with $\gcd(x_1, x_2) = 1$. -/
def primitiveActivePairs (m : ℕ) : Finset (ℕ × ℕ) :=
  (activePairs m).filter fun y =>
    y.1.Coprime y.2 ∧ ∃ x ∈ quadReps (y.1 ^ 3) (y.2 ^ 3) m, x.1.Coprime x.2

lemma primitiveActivePairs_subset (m : ℕ) : primitiveActivePairs m ⊆ activePairs m :=
  filter_subset _ _

/-- A pair is primitive iff it consists of coprime squarefree numbers and has a solution
$(x_1, x_2)$ with $\gcd(x_1, x_2) = 1$. -/
lemma mem_primitiveActivePairs {m : ℕ} {y : ℕ × ℕ} : y ∈ primitiveActivePairs m ↔
    Squarefree y.1 ∧ Squarefree y.2 ∧ y.1.Coprime y.2 ∧ ∃ x₁ x₂ : ℕ, 0 < x₁ ∧ 0 < x₂ ∧
      x₁.Coprime x₂ ∧ x₁ ^ 2 * y.1 ^ 3 + x₂ ^ 2 * y.2 ^ 3 = m := by
  constructor
  · intro hy
    obtain ⟨hy, hc, x, hx, hxc⟩ := mem_filter.1 hy
    obtain ⟨hs₁, hs₂, -⟩ := mem_activePairs.1 hy
    simp only [quadReps, mem_filter, mem_product, mem_Icc] at hx
    exact ⟨hs₁, hs₂, hc, x.1, x.2, hx.1.1.1, hx.1.2.1, hxc, by rw [← hx.2]; ring⟩
  · rintro ⟨hs₁, hs₂, hc, x₁, x₂, hx₁, hx₂, hxc, h⟩
    exact mem_filter.2 ⟨mem_activePairs.2 ⟨hs₁, hs₂, x₁, x₂, hx₁, hx₂, h⟩, hc, _,
      mem_quadReps_of_eq hx₁ hx₂ (Nat.pos_of_ne_zero hs₁.ne_zero)
        (Nat.pos_of_ne_zero hs₂.ne_zero) h, hxc⟩

/-- `primitiveActivePairs m` is symmetric in $(y_1, y_2)$. -/
lemma swap_mem_primitiveActivePairs {m : ℕ} {y : ℕ × ℕ} (hy : y ∈ primitiveActivePairs m) :
    y.swap ∈ primitiveActivePairs m := by
  obtain ⟨hs₁, hs₂, hc, x₁, x₂, hx₁, hx₂, hxc, h⟩ := mem_primitiveActivePairs.1 hy
  exact mem_primitiveActivePairs.2
    ⟨hs₂, hs₁, hc.symm, x₂, x₁, hx₂, hx₁, hxc.symm, (add_comm _ _).trans h⟩

/-- **The divisor decomposition.** A pair is active for $n$ iff it is $(g y_1', g y_2')$ for a
primitive pair $(y_1', y_2')$ of $n / (d^2 g^3)$, where $d^2 g^3 \mid n$ and $g$ is squarefree
and coprime to $y_1' y_2'$. For a solution $(x_1, x_2)$ of the active pair, take
$g = \gcd(y_1, y_2)$ and $d = \gcd(x_1, x_2)$. Then $(x_1 / d, x_2 / d)$ is a solution of the
primitive pair. -/
theorem mem_activePairs_iff_exists_primitive {n : ℕ} {y : ℕ × ℕ} :
    y ∈ activePairs n ↔ ∃ d g : ℕ, ∃ y' ∈ primitiveActivePairs (n / (d ^ 2 * g ^ 3)),
      0 < d ∧ Squarefree g ∧ g.Coprime (y'.1 * y'.2) ∧ d ^ 2 * g ^ 3 ∣ n ∧
        y = (g * y'.1, g * y'.2) := by
  constructor
  · intro hy
    obtain ⟨y₁, y₂⟩ := y
    obtain ⟨hs₁, hs₂, x₁, x₂, hx₁, hx₂, h⟩ := mem_activePairs.1 hy
    dsimp only at hs₁ hs₂ h
    obtain ⟨g, a, b, hg, hab, rfl, rfl⟩ :=
      Nat.exists_coprime' (Nat.gcd_pos_of_pos_left y₂ (Nat.pos_of_ne_zero hs₁.ne_zero))
    obtain ⟨d, u, v, hd, huv, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left x₂ hx₁)
    obtain ⟨hag, ha, hsg⟩ := Nat.squarefree_mul_iff.1 hs₁
    obtain ⟨hbg, hb, -⟩ := Nat.squarefree_mul_iff.1 hs₂
    have hn : n = d ^ 2 * g ^ 3 * (u ^ 2 * a ^ 3 + v ^ 2 * b ^ 3) := by rw [← h]; ring
    have hdiv : n / (d ^ 2 * g ^ 3) = u ^ 2 * a ^ 3 + v ^ 2 * b ^ 3 := by
      rw [hn, Nat.mul_div_cancel_left _ (by positivity)]
    refine ⟨d, g, (a, b), ?_, hd, hsg, hag.symm.mul_right hbg.symm, ⟨_, hn⟩,
      Prod.ext (mul_comm _ _) (mul_comm _ _)⟩
    rw [hdiv]
    exact mem_primitiveActivePairs.2 ⟨ha, hb, hab, u, v,
      Nat.pos_of_ne_zero (left_ne_zero_of_mul hx₁.ne'),
      Nat.pos_of_ne_zero (left_ne_zero_of_mul hx₂.ne'), huv, rfl⟩
  · rintro ⟨d, g, y', hy', hd, hg, hgy, hdvd, rfl⟩
    obtain ⟨hs₁, hs₂, -, x₁, x₂, hx₁, hx₂, -, h⟩ := mem_primitiveActivePairs.1 hy'
    refine mem_activePairs.2 ⟨Nat.squarefree_mul_iff.2 ⟨hgy.coprime_mul_right_right, hg, hs₁⟩,
      Nat.squarefree_mul_iff.2 ⟨hgy.coprime_mul_left_right, hg, hs₂⟩, d * x₁, d * x₂,
      by positivity, by positivity, ?_⟩
    calc (d * x₁) ^ 2 * (g * y'.1) ^ 3 + (d * x₂) ^ 2 * (g * y'.2) ^ 3
        = d ^ 2 * g ^ 3 * (x₁ ^ 2 * y'.1 ^ 3 + x₂ ^ 2 * y'.2 ^ 3) := by ring
      _ = n := by rw [h, Nat.mul_div_cancel' hdvd]

/-- By the divisor decomposition, a bound $K$ for the primitive pairs of the divisors of $n$
gives the bound $d(n)^2 K$ for the active pairs of $n$. -/
theorem card_activePairs_le_card_divisors_sq_mul {n K : ℕ}
    (hK : ∀ m ∈ n.divisors, #(primitiveActivePairs m) ≤ K) :
    #(activePairs n) ≤ #n.divisors ^ 2 * K := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp [activePairs, cubePairs]
  set s := (n.divisors ×ˢ n.divisors).filter fun p => p.1 ^ 2 * p.2 ^ 3 ∣ n
  have hsub : activePairs n ⊆ s.biUnion fun p =>
      (primitiveActivePairs (n / (p.1 ^ 2 * p.2 ^ 3))).image
        fun y' => (p.2 * y'.1, p.2 * y'.2) := by
    intro y hy
    obtain ⟨d, g, y', hy', -, -, -, hdvd, rfl⟩ := mem_activePairs_iff_exists_primitive.1 hy
    refine mem_biUnion.2 ⟨(d, g), mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, hdvd⟩,
      mem_image.2 ⟨y', hy', rfl⟩⟩
    · exact Nat.mem_divisors.2
        ⟨(dvd_pow_self d two_ne_zero).trans ((dvd_mul_right _ _).trans hdvd), hn⟩
    · exact Nat.mem_divisors.2
        ⟨(dvd_pow_self g three_ne_zero).trans ((dvd_mul_left _ _).trans hdvd), hn⟩
  calc #(activePairs n) ≤ ∑ p ∈ s, #((primitiveActivePairs (n / (p.1 ^ 2 * p.2 ^ 3))).image
          fun y' : ℕ × ℕ => (p.2 * y'.1, p.2 * y'.2)) :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _p ∈ s, K := sum_le_sum fun p hp => card_image_le.trans
        (hK _ (Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (mem_filter.1 hp).2, hn⟩))
    _ = #s * K := by rw [sum_const, smul_eq_mul]
    _ ≤ #n.divisors ^ 2 * K :=
        Nat.mul_le_mul_right K ((card_filter_le _ _).trans_eq (by rw [card_product, sq]))

/-- **The reduction to primitive pairs.** A bound $\ll m^{\theta}$ for the number of
primitive pairs gives the bound $\ll_\varepsilon n^{\theta + \varepsilon}$ for the number of
active pairs. -/
theorem card_activePairs_le_of_card_primitiveActivePairs_le {θ C : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ m : ℕ, (#(primitiveActivePairs m) : ℝ) ≤ C * (m : ℝ) ^ θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C' : ℝ, ∀ n : ℕ, (#(activePairs n) : ℝ) ≤ C' * (n : ℝ) ^ (θ + ε) := by
  obtain ⟨C₁, hC₁⟩ := card_divisors_le_rpow (half_pos hε)
  refine ⟨C₁ ^ 2 * max C 0, fun n => ?_⟩
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hK : ∀ m ∈ n.divisors, #(primitiveActivePairs m) ≤ ⌊max C 0 * (n : ℝ) ^ θ⌋₊ := by
    intro m hm
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast Nat.divisor_le hm
    refine Nat.le_floor ((h m).trans ?_)
    calc C * (m : ℝ) ^ θ ≤ max C 0 * (m : ℝ) ^ θ := by gcongr; exact le_max_left _ _
      _ ≤ max C 0 * (n : ℝ) ^ θ := by gcongr
  have h2 : ((n : ℝ) ^ (ε / 2)) ^ 2 = (n : ℝ) ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
    congr 1
    ring
  calc (#(activePairs n) : ℝ) ≤ (#n.divisors : ℝ) ^ 2 * ⌊max C 0 * (n : ℝ) ^ θ⌋₊ := by
        exact_mod_cast card_activePairs_le_card_divisors_sq_mul hK
    _ ≤ (C₁ * (n : ℝ) ^ (ε / 2)) ^ 2 * (max C 0 * (n : ℝ) ^ θ) := by
        gcongr
        · exact hC₁ n
        · exact Nat.floor_le (by positivity)
    _ = C₁ ^ 2 * max C 0 * (n : ℝ) ^ (θ + ε) := by
        rw [Real.rpow_add' hn (by positivity), mul_pow, h2]
        ring

/-! ## Step 3: the surfaces $y_2 = c$ and the product trick

A primitive pair in the box gives a primitive solution on a surface $y_2 = c$, and hence a
solution of $x^2 y^3 \equiv a \pmod{m^3}$ in a box. The product trick bounds the number of
these solutions by the number of solutions in the squared box. The hypothesis
`CompletionBound K` bounds that number. Step 4 proves `CompletionBound 4`. -/

/-- A quadruple lies in `paramReps n` iff it is a solution with $x_i \ge 1$ and $y_i$
squarefree. -/
lemma mem_paramReps {n : ℕ} {p : (ℕ × ℕ) × ℕ × ℕ} : p ∈ paramReps n ↔
    0 < p.1.1 ∧ 0 < p.2.1 ∧ Squarefree p.1.2 ∧ Squarefree p.2.2 ∧
      p.1.1 ^ 2 * p.1.2 ^ 3 + p.2.1 ^ 2 * p.2.2 ^ 3 = n := by
  obtain ⟨⟨x₁, y₁⟩, x₂, y₂⟩ := p
  simp only [paramReps, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨⟨hx₁, -⟩, -⟩, ⟨hx₂, -⟩, -⟩, hs₁, hs₂, h⟩
    exact ⟨hx₁, hx₂, hs₁, hs₂, h⟩
  · rintro ⟨hx₁, hx₂, hs₁, hs₂, h⟩
    have hy₁0 : 0 < y₁ := Nat.pos_of_ne_zero hs₁.ne_zero
    have hy₂0 : 0 < y₂ := Nat.pos_of_ne_zero hs₂.ne_zero
    have h₁ : x₁ ≤ x₁ ^ 2 * y₁ ^ 3 :=
      (Nat.le_self_pow two_ne_zero x₁).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have h₂ : y₁ ≤ x₁ ^ 2 * y₁ ^ 3 :=
      (Nat.le_self_pow three_ne_zero y₁).trans (Nat.le_mul_of_pos_left _ (by positivity))
    have h₃ : x₂ ≤ x₂ ^ 2 * y₂ ^ 3 :=
      (Nat.le_self_pow two_ne_zero x₂).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have h₄ : y₂ ≤ x₂ ^ 2 * y₂ ^ 3 :=
      (Nat.le_self_pow three_ne_zero y₂).trans (Nat.le_mul_of_pos_left _ (by positivity))
    exact ⟨⟨⟨⟨hx₁, by omega⟩, hy₁0, by omega⟩, ⟨hx₂, by omega⟩, hy₂0, by omega⟩, hs₁, hs₂, h⟩

/-- The solutions with all four variables in $[1, X]$. These are the integer points of the
threefold $x_1^2 y_1^3 + x_2^2 y_2^3 = N$ in the cube $[1, X]^4$ with $y_1, y_2$ squarefree. -/
def boxReps (N X : ℕ) : Finset ((ℕ × ℕ) × ℕ × ℕ) :=
  (paramReps N).filter fun p => p.1.1 ≤ X ∧ p.1.2 ≤ X ∧ p.2.1 ≤ X ∧ p.2.2 ≤ X

/-- The solutions in the cube $[1, X]^4$ with $\gcd(y_1, y_2) = \gcd(x_1, x_2) = 1$. -/
def primBoxReps (N X : ℕ) : Finset ((ℕ × ℕ) × ℕ × ℕ) :=
  (boxReps N X).filter fun p => p.1.2.Coprime p.2.2 ∧ p.1.1.Coprime p.2.1

/-- The solutions in the cube $[1, X]^4$ on the surface $y_2 = c$. -/
def fibreReps (N X c : ℕ) : Finset ((ℕ × ℕ) × ℕ × ℕ) :=
  (boxReps N X).filter fun p => p.2.2 = c

/-- A quadruple lies in `fibreReps N X c` iff it is a solution in the cube $[1, X]^4$ with
$y_2 = c$. -/
lemma mem_fibreReps {N X c : ℕ} {q : (ℕ × ℕ) × ℕ × ℕ} : q ∈ fibreReps N X c ↔
    ((0 < q.1.1 ∧ 0 < q.2.1 ∧ Squarefree q.1.2 ∧ Squarefree q.2.2 ∧
      q.1.1 ^ 2 * q.1.2 ^ 3 + q.2.1 ^ 2 * q.2.2 ^ 3 = N) ∧
      q.1.1 ≤ X ∧ q.1.2 ≤ X ∧ q.2.1 ≤ X ∧ q.2.2 ≤ X) ∧ q.2.2 = c := by
  simp only [fibreReps, boxReps, mem_filter, mem_paramReps]

/-- A solution on the surface $y_2 = c$ satisfies $x_1^2 y_1^3 \equiv N \pmod{c^3}$. -/
lemma sq_mul_cube_modEq_of_mem_fibreReps {N X c : ℕ} {q : (ℕ × ℕ) × ℕ × ℕ}
    (hq : q ∈ fibreReps N X c) : q.1.1 ^ 2 * q.1.2 ^ 3 ≡ N [MOD c ^ 3] := by
  obtain ⟨⟨⟨-, -, -, -, h⟩, -⟩, rfl⟩ := mem_fibreReps.1 hq
  rw [Nat.ModEq, ← h, Nat.add_mul_mod_self_right]

/-- For a solution with $\gcd(y_1, y_2) = 1$ we have $\gcd(y_2, N) = \gcd(y_2, x_1)$. So the
condition $\gcd(y_2, N) = 1$ is not automatic for primitive solutions: it is the extra
condition $\gcd(x_1, y_2) = 1$. -/
lemma gcd_eq_gcd_of_mem_primBoxReps {N X : ℕ} {q : (ℕ × ℕ) × ℕ × ℕ}
    (hq : q ∈ primBoxReps N X) : q.2.2.gcd N = q.2.2.gcd q.1.1 := by
  obtain ⟨hq, hy, -⟩ := mem_filter.1 hq
  obtain ⟨hq, -⟩ := mem_filter.1 hq
  obtain ⟨-, -, -, hs, h⟩ := mem_paramReps.1 hq
  have h₁ : q.2.2.gcd N = q.2.2.gcd (q.1.1 ^ 2) := by
    rw [← h, show q.2.1 ^ 2 * q.2.2 ^ 3 = q.2.2 * (q.2.2 ^ 2 * q.2.1 ^ 2) by ring,
      Nat.gcd_add_mul_left_right]
    exact Nat.Coprime.gcd_mul_right_cancel_right _ (Nat.Coprime.pow_left 3 hy)
  rw [h₁]
  refine Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_)
    (Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_pow_self _ two_ne_zero))
  exact (Squarefree.dvd_pow_iff_dvd (hs.squarefree_of_dvd (Nat.gcd_dvd_left _ _))
    two_ne_zero).1 (Nat.gcd_dvd_right _ _)

/-- The primitive solutions in the cube $[1, X]^4$ on the surface $y_2 = c$. -/
def primFibreReps (N X c : ℕ) : Finset ((ℕ × ℕ) × ℕ × ℕ) :=
  (primBoxReps N X).filter fun p => p.2.2 = c

lemma primFibreReps_subset (N X c : ℕ) : primFibreReps N X c ⊆ fibreReps N X c := fun _ hq =>
  mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hq).1).1, (mem_filter.1 hq).2⟩

/-- **From pairs to surfaces.** Let $B \le X$, and let $x \le X$ for every $(x, y)$ with
$y > B_0$ and $x^2 y^3 \le n$. A primitive pair with $B_0 < y_1 \le y_2 \le B$ gives a
primitive solution in the cube $[1, X]^4$ on the surface $y_2 = c$ with $y_1 \le c$. The
pairs with $y_2 \le y_1$ are symmetric. -/
lemma card_primitiveActivePairs_inter_Ioc_le {n B₀ B X : ℕ} (hBX : B ≤ X)
    (hX : ∀ x y : ℕ, B₀ < y → x ^ 2 * y ^ 3 ≤ n → x ≤ X) :
    #(primitiveActivePairs n ∩ Ioc B₀ B ×ˢ Ioc B₀ B) ≤
      2 * ∑ c ∈ Ioc B₀ B, #{q ∈ primFibreReps n X c | q.1.2 ≤ c} := by
  classical
  have hex : ∀ y ∈ primitiveActivePairs n, ∃ x₁ x₂ : ℕ, 0 < x₁ ∧ 0 < x₂ ∧ x₁.Coprime x₂ ∧
      x₁ ^ 2 * y.1 ^ 3 + x₂ ^ 2 * y.2 ^ 3 = n :=
    fun y hy => (mem_primitiveActivePairs.1 hy).2.2.2
  choose! g₁ g₂ hg₁ hg₂ hgc hg using hex
  have hA : #{y ∈ primitiveActivePairs n ∩ Ioc B₀ B ×ˢ Ioc B₀ B | y.1 ≤ y.2} ≤
      ∑ c ∈ Ioc B₀ B, #{q ∈ primFibreReps n X c | q.1.2 ≤ c} := by
    rw [card_eq_sum_card_fiberwise (f := fun y : ℕ × ℕ => y.2) (t := Ioc B₀ B) fun y hy =>
      (mem_product.1 (mem_inter.1 (mem_filter.1 hy).1).2).2]
    refine sum_le_sum fun c _ => card_le_card_of_injOn
      (fun y : ℕ × ℕ => ((g₁ y, y.1), (g₂ y, y.2))) (fun y hyc => ?_) fun y _ y' _ h => ?_
    · obtain ⟨hyP, rfl⟩ := mem_filter.1 (mem_coe.1 hyc)
      obtain ⟨hyP, hle⟩ := mem_filter.1 hyP
      obtain ⟨hy, hbox⟩ := mem_inter.1 hyP
      obtain ⟨h₁, h₂⟩ := mem_product.1 hbox
      obtain ⟨hl₁, hr₁⟩ := mem_Ioc.1 h₁
      obtain ⟨hl₂, hr₂⟩ := mem_Ioc.1 h₂
      obtain ⟨hs₁, hs₂, hc, -⟩ := mem_primitiveActivePairs.1 hy
      have e := hg y hy
      have hp : ((g₁ y, y.1), (g₂ y, y.2)) ∈ paramReps n :=
        mem_paramReps.2 ⟨hg₁ y hy, hg₂ y hy, hs₁, hs₂, e⟩
      have hb : ((g₁ y, y.1), (g₂ y, y.2)) ∈ boxReps n X :=
        mem_filter.2 ⟨hp, hX (g₁ y) y.1 hl₁ (by omega), hr₁.trans hBX,
          hX (g₂ y) y.2 hl₂ (by omega), hr₂.trans hBX⟩
      have hpb : ((g₁ y, y.1), (g₂ y, y.2)) ∈ primBoxReps n X :=
        mem_filter.2 ⟨hb, hc, hgc y hy⟩
      exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨hpb, rfl⟩, hle⟩)
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.2 h.2.2
  have hB : #{y ∈ primitiveActivePairs n ∩ Ioc B₀ B ×ˢ Ioc B₀ B | y.2 ≤ y.1} ≤
      #{y ∈ primitiveActivePairs n ∩ Ioc B₀ B ×ˢ Ioc B₀ B | y.1 ≤ y.2} :=
    card_le_card_of_injOn Prod.swap (fun y hy => by
      obtain ⟨hy, hle⟩ := mem_filter.1 (mem_coe.1 hy)
      obtain ⟨hy, hbox⟩ := mem_inter.1 hy
      obtain ⟨h₁, h₂⟩ := mem_product.1 hbox
      exact mem_coe.2 (mem_filter.2 ⟨mem_inter.2 ⟨swap_mem_primitiveActivePairs hy,
        mem_product.2 ⟨h₂, h₁⟩⟩, hle⟩)) Prod.swap_injective.injOn
  have hsub : primitiveActivePairs n ∩ Ioc B₀ B ×ˢ Ioc B₀ B ⊆
      {y ∈ primitiveActivePairs n ∩ Ioc B₀ B ×ˢ Ioc B₀ B | y.1 ≤ y.2} ∪
        {y ∈ primitiveActivePairs n ∩ Ioc B₀ B ×ˢ Ioc B₀ B | y.2 ≤ y.1} := fun y hy => by
    rcases le_total y.1 y.2 with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨hy, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hy, h⟩)
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  omega

/-- The pairs $(x, y) \in [1, X_1] \times [1, X_2]$ with $x^2 y^3 \equiv a \pmod q$. -/
def congReps (q : ℕ) (a : ZMod q) (X₁ X₂ : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 X₁ ×ˢ Icc 1 X₂).filter fun p => (p.1 : ZMod q) ^ 2 * (p.2 : ZMod q) ^ 3 = a

lemma mem_congReps {q : ℕ} {a : ZMod q} {X₁ X₂ : ℕ} {p : ℕ × ℕ} : p ∈ congReps q a X₁ X₂ ↔
    (1 ≤ p.1 ∧ p.1 ≤ X₁) ∧ (1 ≤ p.2 ∧ p.2 ≤ X₂) ∧
      (p.1 : ZMod q) ^ 2 * (p.2 : ZMod q) ^ 3 = a := by
  simp only [congReps, mem_filter, mem_product, mem_Icc, and_assoc]

/-- **The product trick.** If $(x, y)$ and $(x', y')$ are solutions of
$x^2 y^3 \equiv a \pmod q$ in the box $[1, X_1] \times [1, X_2]$, then $(x x', y y')$ is a
solution of $u^2 v^3 \equiv a^2 \pmod q$ in the box $[1, X_1^2] \times [1, X_2^2]$. The pair
$(u, v)$ comes from at most $d(u)\, d(v)$ pairs of solutions. -/
theorem card_congReps_sq_le (q : ℕ) (a : ZMod q) (X₁ X₂ : ℕ) :
    #(congReps q a X₁ X₂) ^ 2 ≤
      ∑ w ∈ congReps q (a ^ 2) (X₁ ^ 2) (X₂ ^ 2), #w.1.divisors * #w.2.divisors := by
  classical
  have hmaps : ∀ z ∈ congReps q a X₁ X₂ ×ˢ congReps q a X₁ X₂,
      (z.1.1 * z.2.1, z.1.2 * z.2.2) ∈ congReps q (a ^ 2) (X₁ ^ 2) (X₂ ^ 2) := by
    intro z hz
    obtain ⟨h, h'⟩ := mem_product.1 hz
    obtain ⟨⟨hx, hxX⟩, ⟨hy, hyX⟩, he⟩ := mem_congReps.1 h
    obtain ⟨⟨hx', hxX'⟩, ⟨hy', hyX'⟩, he'⟩ := mem_congReps.1 h'
    refine mem_congReps.2 ⟨⟨Nat.mul_pos hx hx', ?_⟩, ⟨Nat.mul_pos hy hy', ?_⟩, ?_⟩
    · exact (Nat.mul_le_mul hxX hxX').trans_eq (sq X₁).symm
    · exact (Nat.mul_le_mul hyX hyX').trans_eq (sq X₂).symm
    · push_cast
      rw [sq a]
      nth_rewrite 1 [← he]
      rw [← he']
      ring
  rw [sq, ← card_product, card_eq_sum_card_fiberwise hmaps]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨⟨hu, -⟩, ⟨hv, -⟩, -⟩ := mem_congReps.1 hw
  rw [← card_product]
  refine card_le_card_of_injOn (fun z => (z.1.1, z.1.2)) (fun z hz => ?_) fun z hz z' hz' h => ?_
  · obtain ⟨-, hzw⟩ := mem_filter.1 (mem_coe.1 hz)
    rw [← hzw]
    exact mem_coe.2 (mem_product.2 ⟨Nat.mem_divisors.2 ⟨Dvd.intro _ rfl, by
      rw [hzw]; exact (Nat.pos_iff_ne_zero.1 hu)⟩, Nat.mem_divisors.2 ⟨Dvd.intro _ rfl, by
      rw [hzw]; exact (Nat.pos_iff_ne_zero.1 hv)⟩⟩)
  · obtain ⟨hzS, hzw⟩ := mem_filter.1 (mem_coe.1 hz)
    obtain ⟨-, hzw'⟩ := mem_filter.1 (mem_coe.1 hz')
    obtain ⟨⟨hx, -⟩, ⟨hy, -⟩, -⟩ := mem_congReps.1 (mem_product.1 hzS).1
    simp only [Prod.mk.injEq] at h
    have e := hzw.trans hzw'.symm
    simp only [Prod.mk.injEq] at e
    have h₁ : z.2.1 = z'.2.1 := Nat.eq_of_mul_eq_mul_left hx (e.1.trans (by rw [h.1]))
    have h₂ : z.2.2 = z'.2.2 := Nat.eq_of_mul_eq_mul_left hy (e.2.trans (by rw [h.2]))
    exact Prod.ext (Prod.ext h.1 h.2) (Prod.ext h₁ h₂)

/-- **The completed count.** Let $c$ be squarefree with $\gcd(c, 30) = 1$ and let $a$ be a
unit modulo $c^3$. Then the box $[1, Y_1] \times [1, Y_2]$ contains at most
$$K c^{3/2} \sum_{e \mid c} e^{-3/2} \Big(\frac{2 Y_1 e}{c^3} + 1\Big)
  \Big(\frac{2 Y_2 e}{c^2} + 1\Big)$$
solutions of $x^2 y^3 \equiv a \pmod{c^3}$. The contribution of $e = c$ is at least
$4 K Y_1 Y_2 / c^3$, a multiple of the expected number of solutions. The contribution of
$e = 1$ is at least $K c^{3/2}$, a multiple of the square root of the modulus.
`completionBound_four` proves it for $K = 4$. -/
def CompletionBound (K : ℝ) : Prop :=
  ∀ c : ℕ, Squarefree c → c.Coprime 30 → ∀ (a : (ZMod (c ^ 3))ˣ) (Y₁ Y₂ : ℕ),
    (#(congReps (c ^ 3) (a : ZMod (c ^ 3)) Y₁ Y₂) : ℝ) ≤ K * ((c : ℝ) * √(c : ℝ)) *
      ∑ e ∈ c.divisors, (2 * (Y₁ : ℝ) * e / (c : ℝ) ^ 3 + 1) *
        (2 * (Y₂ : ℝ) * e / (c : ℝ) ^ 2 + 1) / ((e : ℝ) * √(e : ℝ))

/-- The empty box for $c = 1$ shows that `CompletionBound K` needs $K \ge 0$. -/
lemma CompletionBound.nonneg {K : ℝ} (h : CompletionBound K) : 0 ≤ K := by
  simpa [congReps] using h 1 squarefree_one (Nat.coprime_one_left 30) 1 0 0

/-- The modulus $m = c / \gcd(c, 30 N)$ of a squarefree $c$. It is squarefree and coprime to
$30$, to $N$ and to $g = \gcd(c, N)$, and $c \le 30 g m$. -/
lemma div_gcd_thirty_mul {c : ℕ} (hc : Squarefree c) (N : ℕ) :
    c / c.gcd (30 * N) ∣ c ∧ Squarefree (c / c.gcd (30 * N)) ∧
      (c / c.gcd (30 * N)).Coprime 30 ∧ (c.gcd N).Coprime (c / c.gcd (30 * N)) ∧
      N.Coprime (c / c.gcd (30 * N)) ∧ c ≤ 30 * c.gcd N * (c / c.gcd (30 * N)) := by
  have hcm : c.gcd (30 * N) * (c / c.gcd (30 * N)) = c :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hmc : c / c.gcd (30 * N) ∣ c := Dvd.intro_left _ hcm
  obtain ⟨hGm, -, hm⟩ := Nat.squarefree_mul_iff.1 (hcm.symm ▸ hc)
  have key : ∀ k : ℕ, k ∣ 30 * N → k.Coprime (c / c.gcd (30 * N)) := fun k hk =>
    Nat.dvd_one.1 ((Nat.dvd_gcd (Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans hmc)
      ((Nat.gcd_dvd_left _ _).trans hk)) (Nat.gcd_dvd_right _ _)).trans hGm.dvd)
  refine ⟨hmc, hm, (key 30 (dvd_mul_right _ _)).symm,
    key _ ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _)), key N (dvd_mul_left _ _), ?_⟩
  calc c = c.gcd (30 * N) * (c / c.gcd (30 * N)) := hcm.symm
    _ ≤ 30 * c.gcd N * (c / c.gcd (30 * N)) := by
        refine Nat.mul_le_mul_right _ ?_
        have h₁ := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ (by norm_num))
          (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc.ne_zero)))
          (Nat.gcd_mul_right_dvd_mul_gcd c 30 N)
        exact h₁.trans (Nat.mul_le_mul_right _ (Nat.gcd_le_right _ (by norm_num)))

/-- A simpler form of `CompletionBound K` for $Y_2 \ge c^2$: at most
$3 K\, d(c)\, (2 Y_1 Y_2 / c^3 + Y_2 / c^{1/2})$ solutions. -/
lemma card_congReps_le_of_completionBound {K : ℝ} (h : CompletionBound K) {c : ℕ}
    (hc : Squarefree c) (hc30 : c.Coprime 30) (a : (ZMod (c ^ 3))ˣ) (Y₁ : ℕ) {Y₂ : ℕ}
    (hY : c ^ 2 ≤ Y₂) :
    (#(congReps (c ^ 3) (a : ZMod (c ^ 3)) Y₁ Y₂) : ℝ) ≤
      3 * K * #c.divisors * (2 * (Y₁ : ℝ) * Y₂ / (c : ℝ) ^ 3 + Y₂ / √(c : ℝ)) := by
  have hK := h.nonneg
  have hc0 : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc.ne_zero
  obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ, 0 < s ∧ (c : ℝ) = s ^ 2 :=
    ⟨√(c : ℝ), Real.sqrt_pos.2 hc0, (Real.sq_sqrt hc0.le).symm⟩
  have hsqrt : √(c : ℝ) = s := by rw [hs2, Real.sqrt_sq hs.le]
  have hY' : s ^ 4 ≤ (Y₂ : ℝ) := by
    have h₁ : ((c ^ 2 : ℕ) : ℝ) ≤ Y₂ := by exact_mod_cast hY
    calc s ^ 4 = ((c ^ 2 : ℕ) : ℝ) := by push_cast; rw [hs2]; ring
      _ ≤ Y₂ := h₁
  have hY₁ : (0 : ℝ) ≤ Y₁ := Y₁.cast_nonneg
  have hterm : ∀ e ∈ c.divisors, (2 * (Y₁ : ℝ) * e / (c : ℝ) ^ 3 + 1) *
      (2 * (Y₂ : ℝ) * e / (c : ℝ) ^ 2 + 1) / ((e : ℝ) * √(e : ℝ)) ≤
        3 * (2 * (Y₁ : ℝ) * Y₂ / (c : ℝ) ^ 3 + Y₂ / s) / ((c : ℝ) * s) := by
    intro e he
    have he1 : (1 : ℝ) ≤ e := by exact_mod_cast Nat.pos_of_mem_divisors he
    have hec : (e : ℝ) ≤ c := by exact_mod_cast Nat.divisor_le he
    obtain ⟨t, ht, ht2⟩ : ∃ t : ℝ, 0 < t ∧ (e : ℝ) = t ^ 2 :=
      ⟨√(e : ℝ), Real.sqrt_pos.2 (by linarith), (Real.sq_sqrt (by linarith)).symm⟩
    have ht1 : 1 ≤ t := by nlinarith
    have hts : t ≤ s := by nlinarith
    have hst : 1 ≤ s * t := by nlinarith
    have ha : 4 * (Y₁ : ℝ) * Y₂ * t ^ 4 ≤ 4 * (Y₁ : ℝ) * Y₂ * (s * t ^ 3) := by
      have : t ^ 4 ≤ s * t ^ 3 := by nlinarith [pow_pos ht 3]
      gcongr
    have hb : 2 * (Y₁ : ℝ) * t ^ 2 * s ^ 4 ≤ 2 * (Y₁ : ℝ) * Y₂ * (s * t ^ 3) := by
      have h₁ : t ^ 2 * s ^ 4 ≤ Y₂ * (s * t ^ 3) := by
        have : t ^ 2 ≤ s * t ^ 3 := by nlinarith [pow_pos ht 2]
        calc t ^ 2 * s ^ 4 ≤ (s * t ^ 3) * Y₂ := by gcongr
          _ = Y₂ * (s * t ^ 3) := mul_comm _ _
      calc 2 * (Y₁ : ℝ) * t ^ 2 * s ^ 4 = 2 * (Y₁ : ℝ) * (t ^ 2 * s ^ 4) := by ring
        _ ≤ 2 * (Y₁ : ℝ) * (Y₂ * (s * t ^ 3)) := by gcongr
        _ = 2 * (Y₁ : ℝ) * Y₂ * (s * t ^ 3) := by ring
    have ht3 : 1 ≤ t ^ 3 := one_le_pow₀ ht1
    have hc' : 2 * (Y₂ : ℝ) * t ^ 2 * s ^ 6 ≤ 2 * (Y₂ : ℝ) * s ^ 6 * t ^ 3 := by
      have : t ^ 2 ≤ t ^ 3 := pow_le_pow_right₀ ht1 (by norm_num)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) Y₂) (pow_pos hs 6).le]
    have hd : s ^ 10 ≤ (Y₂ : ℝ) * s ^ 6 * t ^ 3 := by
      calc s ^ 10 = s ^ 4 * s ^ 6 * 1 := by ring
        _ ≤ (Y₂ : ℝ) * s ^ 6 * t ^ 3 := by gcongr
    have core : (2 * (Y₁ : ℝ) * t ^ 2 + s ^ 6) * (2 * (Y₂ : ℝ) * t ^ 2 + s ^ 4) ≤
        3 * s * t ^ 3 * (2 * (Y₁ : ℝ) * Y₂ + Y₂ * s ^ 5) := by nlinarith
    rw [show √(e : ℝ) = t by rw [ht2, Real.sqrt_sq ht.le], ht2, hs2, ← sub_nonneg]
    have e₁ : 3 * (2 * (Y₁ : ℝ) * Y₂ / (s ^ 2) ^ 3 + Y₂ / s) / (s ^ 2 * s) -
        (2 * (Y₁ : ℝ) * t ^ 2 / (s ^ 2) ^ 3 + 1) * (2 * (Y₂ : ℝ) * t ^ 2 / (s ^ 2) ^ 2 + 1) /
          (t ^ 2 * t) = (3 * s * t ^ 3 * (2 * (Y₁ : ℝ) * Y₂ + Y₂ * s ^ 5) -
            (2 * (Y₁ : ℝ) * t ^ 2 + s ^ 6) * (2 * (Y₂ : ℝ) * t ^ 2 + s ^ 4)) /
              (s ^ 10 * t ^ 3) := by
      field_simp
    rw [e₁]
    exact div_nonneg (sub_nonneg.2 core) (by positivity)
  calc (#(congReps (c ^ 3) (a : ZMod (c ^ 3)) Y₁ Y₂) : ℝ)
      ≤ K * ((c : ℝ) * √(c : ℝ)) * ∑ e ∈ c.divisors, (2 * (Y₁ : ℝ) * e / (c : ℝ) ^ 3 + 1) *
          (2 * (Y₂ : ℝ) * e / (c : ℝ) ^ 2 + 1) / ((e : ℝ) * √(e : ℝ)) := h c hc hc30 a Y₁ Y₂
    _ ≤ K * ((c : ℝ) * √(c : ℝ)) * ∑ _e ∈ c.divisors,
          3 * (2 * (Y₁ : ℝ) * Y₂ / (c : ℝ) ^ 3 + Y₂ / s) / ((c : ℝ) * s) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
    _ = 3 * K * #c.divisors * (2 * (Y₁ : ℝ) * Y₂ / (c : ℝ) ^ 3 + Y₂ / √(c : ℝ)) := by
        rw [sum_const, nsmul_eq_mul, hsqrt]
        have hcs : (c : ℝ) * s ≠ 0 := by positivity
        generalize 2 * (Y₁ : ℝ) * Y₂ / (c : ℝ) ^ 3 + Y₂ / s = W
        generalize (c : ℝ) * s = x at hcs ⊢
        rw [show K * x * ((#c.divisors : ℝ) * (3 * W / x)) = 3 * K * #c.divisors * W * (x / x) by
          ring, div_self hcs, mul_one]

/-- **Fibres in a rectangular box.** Let $g = \gcd(c, N)$ and let $m \mid c$ be coprime to
$g$ and $N$. A primitive solution on the surface $y_2 = c$ with $y_1 \le Y$ gives the solution
$(x_1 / g, y_1)$ of $x^2 y^3 \equiv N g^{-2} \pmod{m^3}$ in the box
$[1, X / g] \times [1, Y]$, and this pair determines the solution. -/
theorem exists_card_filter_primFibreReps_le_card_congReps (N X Y : ℕ) {c m : ℕ} (hmc : m ∣ c)
    (hgm : (c.gcd N).Coprime m) (hNm : N.Coprime m) :
    ∃ a : (ZMod (m ^ 3))ˣ, #{q ∈ primFibreReps N X c | q.1.2 ≤ Y} ≤
      #(congReps (m ^ 3) (a : ZMod (m ^ 3)) (X / c.gcd N) Y) := by
  have hgx : ∀ q ∈ primFibreReps N X c, c.gcd N ∣ q.1.1 := fun q hq => by
    have h := gcd_eq_gcd_of_mem_primBoxReps (mem_filter.1 hq).1
    rw [(mem_filter.1 hq).2] at h
    exact h ▸ Nat.gcd_dvd_right _ _
  refine ⟨ZMod.unitOfCoprime N (hNm.pow_right 3) *
    (ZMod.unitOfCoprime (c.gcd N) (hgm.pow_right 3))⁻¹ ^ 2,
    card_le_card_of_injOn (fun q => (q.1.1 / c.gcd N, q.1.2)) (fun q hq => ?_)
      fun q hq q' hq' h => ?_⟩
  · obtain ⟨hq, hqY⟩ := mem_filter.1 (mem_coe.1 hq)
    obtain ⟨⟨⟨hx₁, -, hs₁, hs₂, -⟩, hx₁X, -, -, -⟩, hqc⟩ :=
      mem_fibreReps.1 (primFibreReps_subset N X c hq)
    have hg0 : 0 < c.gcd N := Nat.gcd_pos_of_pos_left _ (hqc ▸ Nat.pos_of_ne_zero hs₂.ne_zero)
    have hmod := (sq_mul_cube_modEq_of_mem_fibreReps (primFibreReps_subset N X c hq)).of_dvd
      (pow_dvd_pow_of_dvd hmc 3)
    have hz : (q.1.1 : ZMod (m ^ 3)) ^ 2 * (q.1.2 : ZMod (m ^ 3)) ^ 3 = (N : ZMod (m ^ 3)) := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod
    refine mem_coe.2 (mem_congReps.2 ⟨⟨Nat.div_pos (Nat.le_of_dvd hx₁ (hgx q hq)) hg0,
      Nat.div_le_div_right hx₁X⟩, ⟨Nat.pos_of_ne_zero hs₁.ne_zero, hqY⟩, ?_⟩)
    have e : ((ZMod.unitOfCoprime (c.gcd N) (hgm.pow_right 3))⁻¹ : (ZMod (m ^ 3))ˣ).val *
        (c.gcd N : ZMod (m ^ 3)) = 1 := by
      rw [← ZMod.coe_unitOfCoprime (c.gcd N) (hgm.pow_right 3)]
      exact Units.inv_mul _
    have hxg : (q.1.1 : ZMod (m ^ 3)) = (c.gcd N : ZMod (m ^ 3)) * (q.1.1 / c.gcd N : ℕ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (hgx q hq)]
    rw [Units.val_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← hz, hxg]
    linear_combination (-(((q.1.1 / c.gcd N : ℕ) : ZMod (m ^ 3)) ^ 2 *
      (q.1.2 : ZMod (m ^ 3)) ^ 3) *
        (((ZMod.unitOfCoprime (c.gcd N) (hgm.pow_right 3))⁻¹ : (ZMod (m ^ 3))ˣ).val *
          (c.gcd N : ZMod (m ^ 3)) + 1)) * e
  · obtain ⟨hq, -⟩ := mem_filter.1 (mem_coe.1 hq)
    obtain ⟨hq', -⟩ := mem_filter.1 (mem_coe.1 hq')
    obtain ⟨⟨⟨-, -, -, hs₂, hN⟩, -⟩, hqc⟩ := mem_fibreReps.1 (primFibreReps_subset N X c hq)
    obtain ⟨⟨⟨-, -, -, -, hN'⟩, -⟩, hqc'⟩ := mem_fibreReps.1 (primFibreReps_subset N X c hq')
    have hc0 : 0 < c := hqc ▸ Nat.pos_of_ne_zero hs₂.ne_zero
    simp only [Prod.mk.injEq] at h
    have h₁ : q.1.1 = q'.1.1 := by
      rw [← Nat.div_mul_cancel (hgx q hq), ← Nat.div_mul_cancel (hgx q' hq'), h.1]
    have h₂ : q.2.1 ^ 2 * c ^ 3 = q'.2.1 ^ 2 * c ^ 3 := by
      rw [hqc] at hN
      rw [hqc'] at hN'
      rw [h₁, h.2] at hN
      omega
    have h₃ : q.2.1 = q'.2.1 :=
      Nat.pow_left_injective two_ne_zero (Nat.eq_of_mul_eq_mul_right (by positivity) h₂)
    exact Prod.ext (Prod.ext h₁ h.2) (Prod.ext h₃ (hqc.trans hqc'.symm))

/-- **The fibre bound in a rectangular box.** Let $T$ bound the divisor function on
$[1, X^2]$, let $c \le Y \le X$ and $m = c / \gcd(c, 30 N)$. Under `CompletionBound K`, the
number $F$ of primitive solutions in the cube $[1, X]^4$ on the surface $y_2 = c$ with
$y_1 \le Y$ satisfies $F^2 \le 3 K T^3 (1800 X^2 Y^2 / (c^2 m) + Y^2 / m^{1/2})$. The proof
applies the product trick to the box $[1, X / g] \times [1, Y]$ of
`exists_card_filter_primFibreReps_le_card_congReps`. -/
theorem card_filter_primFibreReps_sq_le {K T : ℝ} (h : CompletionBound K) (hT0 : 0 ≤ T)
    {N X Y : ℕ} (hT : ∀ n ∈ Icc 1 (X ^ 2), (#n.divisors : ℝ) ≤ T) (hYX : Y ≤ X) {c : ℕ}
    (hcY : c ≤ Y) :
    (#{q ∈ primFibreReps N X c | q.1.2 ≤ Y} : ℝ) ^ 2 ≤ 3 * K * T ^ 3 *
      (1800 * ((X : ℝ) ^ 2 * (Y : ℝ) ^ 2) / ((c : ℝ) ^ 2 * (c / c.gcd (30 * N) : ℕ)) +
        (Y : ℝ) ^ 2 / √((c / c.gcd (30 * N) : ℕ) : ℝ)) := by
  have hK := h.nonneg
  rcases ({q ∈ primFibreReps N X c | q.1.2 ≤ Y}).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · rw [he, card_empty, Nat.cast_zero, zero_pow two_ne_zero]
    positivity
  obtain ⟨⟨⟨-, -, -, hs₂, -⟩, -⟩, hpc⟩ :=
    mem_fibreReps.1 (primFibreReps_subset N X c (mem_filter.1 hp).1)
  rw [hpc] at hs₂
  have hc0 : 0 < c := Nat.pos_of_ne_zero hs₂.ne_zero
  obtain ⟨hmc, hms, hm30, hgm, hNm, hle⟩ := div_gcd_thirty_mul hs₂ N
  obtain ⟨a, ha⟩ := exists_card_filter_primFibreReps_le_card_congReps N X Y hmc hgm hNm
  have hg0 : 0 < c.gcd N := Nat.gcd_pos_of_pos_left _ hc0
  generalize c / c.gcd (30 * N) = m at hmc hms hm30 hgm hNm hle a ha ⊢
  generalize c.gcd N = g at hgm hle ha hg0
  have hm0 : 0 < m := Nat.pos_of_ne_zero hms.ne_zero
  have hmY : m ≤ Y := (Nat.le_of_dvd hc0 hmc).trans hcY
  have hsum : ((∑ w ∈ congReps (m ^ 3) ((a : ZMod (m ^ 3)) ^ 2) ((X / g) ^ 2) (Y ^ 2),
      #w.1.divisors * #w.2.divisors : ℕ) : ℝ) ≤
        #(congReps (m ^ 3) ((a : ZMod (m ^ 3)) ^ 2) ((X / g) ^ 2) (Y ^ 2)) * T ^ 2 := by
    push_cast
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun w hw => ?_
    obtain ⟨⟨hu, huX⟩, ⟨hv, hvY⟩, -⟩ := mem_congReps.1 hw
    have h₁ := hT w.1 (mem_Icc.2 ⟨hu, huX.trans (Nat.pow_le_pow_left (Nat.div_le_self _ _) 2)⟩)
    have h₂ := hT w.2 (mem_Icc.2 ⟨hv, hvY.trans (Nat.pow_le_pow_left hYX 2)⟩)
    rw [sq]
    exact mul_le_mul h₁ h₂ (Nat.cast_nonneg _) hT0
  have hcomp := card_congReps_le_of_completionBound h hms hm30 (a ^ 2) ((X / g) ^ 2)
    (Nat.pow_le_pow_left hmY 2)
  rw [Units.val_pow_eq_pow_val] at hcomp
  have hdm : (#m.divisors : ℝ) ≤ T :=
    hT m (mem_Icc.2 ⟨hm0, hmY.trans (hYX.trans (Nat.le_self_pow two_ne_zero X))⟩)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
  have hleR : (c : ℝ) ≤ 30 * g * m := by exact_mod_cast hle
  have hdiv : (((X / g) ^ 2 : ℕ) : ℝ) ≤ ((X : ℝ) / g) ^ 2 := by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) Nat.cast_div_le 2
  have hmain : 2 * (((X / g) ^ 2 : ℕ) : ℝ) * ((Y ^ 2 : ℕ) : ℝ) / (m : ℝ) ^ 3 ≤
      1800 * ((X : ℝ) ^ 2 * (Y : ℝ) ^ 2) / ((c : ℝ) ^ 2 * m) := by
    calc 2 * (((X / g) ^ 2 : ℕ) : ℝ) * ((Y ^ 2 : ℕ) : ℝ) / (m : ℝ) ^ 3
        ≤ 2 * ((X : ℝ) / g) ^ 2 * ((Y ^ 2 : ℕ) : ℝ) / (m : ℝ) ^ 3 := by gcongr
      _ = 2 * ((X : ℝ) ^ 2 * (Y : ℝ) ^ 2) / ((g : ℝ) ^ 2 * (m : ℝ) ^ 3) := by
          push_cast
          field_simp
      _ ≤ 1800 * ((X : ℝ) ^ 2 * (Y : ℝ) ^ 2) / ((c : ℝ) ^ 2 * m) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h₁ : (c : ℝ) ^ 2 ≤ (30 * g * m) ^ 2 := pow_le_pow_left₀ hcR.le hleR 2
          calc 2 * ((X : ℝ) ^ 2 * (Y : ℝ) ^ 2) * ((c : ℝ) ^ 2 * m)
              ≤ 2 * ((X : ℝ) ^ 2 * (Y : ℝ) ^ 2) * ((30 * g * m) ^ 2 * m) := by gcongr
            _ = 1800 * ((X : ℝ) ^ 2 * (Y : ℝ) ^ 2) * ((g : ℝ) ^ 2 * (m : ℝ) ^ 3) := by ring
  calc (#{q ∈ primFibreReps N X c | q.1.2 ≤ Y} : ℝ) ^ 2
      ≤ (#(congReps (m ^ 3) (a : ZMod (m ^ 3)) (X / g) Y) : ℝ) ^ 2 := by gcongr
    _ ≤ ((∑ w ∈ congReps (m ^ 3) ((a : ZMod (m ^ 3)) ^ 2) ((X / g) ^ 2) (Y ^ 2),
          #w.1.divisors * #w.2.divisors : ℕ) : ℝ) := by
        exact_mod_cast card_congReps_sq_le (m ^ 3) (a : ZMod (m ^ 3)) (X / g) Y
    _ ≤ #(congReps (m ^ 3) ((a : ZMod (m ^ 3)) ^ 2) ((X / g) ^ 2) (Y ^ 2)) * T ^ 2 := hsum
    _ ≤ 3 * K * #m.divisors * (2 * (((X / g) ^ 2 : ℕ) : ℝ) * ((Y ^ 2 : ℕ) : ℝ) / (m : ℝ) ^ 3 +
          ((Y ^ 2 : ℕ) : ℝ) / √(m : ℝ)) * T ^ 2 := by gcongr
    _ ≤ 3 * K * T * (1800 * ((X : ℝ) ^ 2 * (Y : ℝ) ^ 2) / ((c : ℝ) ^ 2 * m) +
          (Y : ℝ) ^ 2 / √(m : ℝ)) * T ^ 2 := by
        gcongr
        exact (Nat.cast_pow Y 2).le
    _ = 3 * K * T ^ 3 * (1800 * ((X : ℝ) ^ 2 * (Y : ℝ) ^ 2) / ((c : ℝ) ^ 2 * m) +
          (Y : ℝ) ^ 2 / √(m : ℝ)) := by ring

/-! ## Step 4: finite Fourier completion modulo $c^3$

This section proves `CompletionBound 4` (`completionBound_four`) by finite Fourier analysis on
`ZMod (c ^ 3)`. The proof needs $\gcd(c, 30) = 1$. It does not use that $c$ is squarefree. -/

/-- **The parametrization of the solutions.** Let $a$ be a unit. The solutions of
$x^2 y^3 = a$ are the pairs $(t^3 a^{-1}, a t^{-2})$ for a unit $t$. Every solution comes from
exactly one unit, namely $t = x y$. -/
theorem sq_mul_cube_eq_iff_existsUnique_unit {R : Type*} [CommRing R] (a : Rˣ) (x y : R) :
    x ^ 2 * y ^ 3 = a ↔ ∃! t : Rˣ, x = ↑(t ^ 3 * a⁻¹) ∧ y = ↑(a * (t ^ 2)⁻¹) := by
  have huniq : ∀ t : Rˣ, x = ↑(t ^ 3 * a⁻¹) ∧ y = ↑(a * (t ^ 2)⁻¹) → (t : R) = x * y := by
    rintro t ⟨rfl, rfl⟩
    rw [← Units.val_mul]
    congr 1
    rw [mul_assoc, inv_mul_cancel_left, pow_succ t 2, mul_inv_cancel_comm]
  constructor
  · intro h
    have hxy : x * y * (x * y ^ 2 * ↑a⁻¹) = 1 := by
      rw [show x * y * (x * y ^ 2 * ↑a⁻¹) = x ^ 2 * y ^ 3 * ↑a⁻¹ by ring, h, Units.mul_inv]
    refine ⟨⟨x * y, x * y ^ 2 * ↑a⁻¹, hxy, (mul_comm _ _).trans hxy⟩, ⟨?_, ?_⟩, fun t ht =>
      Units.ext (huniq t ht)⟩
    · rw [Units.val_mul, Units.val_pow_eq_pow_val,
        show (x * y) ^ 3 * ↑a⁻¹ = x * (x ^ 2 * y ^ 3) * ↑a⁻¹ by ring, h, mul_assoc,
        Units.mul_inv, mul_one]
    · rw [Units.val_mul, Units.eq_mul_inv_iff_mul_eq, Units.val_pow_eq_pow_val, ← h]
      ring
  · rintro ⟨t, ⟨rfl, rfl⟩, -⟩
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [mul_pow, mul_pow, ← pow_mul, inv_pow, inv_pow, ← pow_mul]
    calc t ^ (3 * 2) * (a ^ 2)⁻¹ * (a ^ 3 * (t ^ (2 * 3))⁻¹)
        = t ^ 6 * (t ^ 6)⁻¹ * ((a ^ 2)⁻¹ * (a ^ 2 * a)) := by
          rw [pow_succ a 2]
          ac_rfl
      _ = a := by rw [mul_inv_cancel, one_mul, inv_mul_cancel_left]

lemma natCast_pow_three_eq_zero (c : ℕ) : (c : ZMod (c ^ 3)) ^ 3 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- The unit $1 + c s$ of `ZMod (c ^ 3)`. Its inverse is $1 - c s + c^2 s^2$. -/
def oneAddMul (c : ℕ) (s : ZMod (c ^ 3)) : (ZMod (c ^ 3))ˣ where
  val := 1 + c * s
  inv := 1 - c * s + c ^ 2 * s ^ 2
  val_inv := by linear_combination s ^ 3 * natCast_pow_three_eq_zero c
  inv_val := by linear_combination s ^ 3 * natCast_pow_three_eq_zero c

/-- The substitution $t \mapsto t (1 + c s)$ multiplies $t^3 a^{-1}$ by $(1 + c s)^3$. -/
lemma val_mul_oneAddMul_pow_three {c : ℕ} (a t : (ZMod (c ^ 3))ˣ) (s : ZMod (c ^ 3)) :
    ((t * oneAddMul c s) ^ 3 * a⁻¹).val =
      (t ^ 3 * a⁻¹).val * (1 + (c : ZMod (c ^ 3)) * s) ^ 3 := by
  rw [mul_pow, mul_right_comm, Units.val_mul, Units.val_pow_eq_pow_val]
  rfl

/-- The substitution $t \mapsto t (1 + c s)$ multiplies $a t^{-2}$ by
$(1 - c s + c^2 s^2)^2$. -/
lemma val_mul_oneAddMul_pow_two {c : ℕ} (a t : (ZMod (c ^ 3))ˣ) (s : ZMod (c ^ 3)) :
    (a * ((t * oneAddMul c s) ^ 2)⁻¹).val =
      (a * (t ^ 2)⁻¹).val * (1 - (c : ZMod (c ^ 3)) * s + (c : ZMod (c ^ 3)) ^ 2 * s ^ 2) ^ 2 := by
  rw [mul_pow, mul_inv, ← mul_assoc, ← inv_pow (oneAddMul c s), Units.val_mul,
    Units.val_pow_eq_pow_val]
  rfl

/-- The number of pairs $(j, j') \in J^2$ with $j - j' \equiv u \pmod n$. For an interval $J$
this is a Fejér kernel. Its Fourier coefficients are the nonnegative numbers `expSumSq ψ J h`
(`sum_expSumSq_mul`). -/
def diffCount {n : ℕ} (J : Finset ℕ) (u : ZMod n) : ℕ :=
  #{p ∈ J ×ˢ J | (p.1 : ZMod n) - p.2 = u}

/-- **The Fejér majorant.** Every $x \in [1, Y]$ is a difference $j - j'$ of at least $Y$
pairs with $j, j' < 2 Y$. So `diffCount (range (2 * Y)) r` is at least $Y$ times the number of
$x \in [1, Y]$ in the class $r$ modulo $n$. -/
lemma card_filter_mul_le_diffCount {n : ℕ} (Y : ℕ) (r : ZMod n) :
    #{x ∈ Icc 1 Y | ((x : ℕ) : ZMod n) = r} * Y ≤ diffCount (range (2 * Y)) r := by
  calc #{x ∈ Icc 1 Y | ((x : ℕ) : ZMod n) = r} * Y
      = #({x ∈ Icc 1 Y | ((x : ℕ) : ZMod n) = r} ×ˢ range Y) := by
        rw [card_product, card_range]
    _ ≤ diffCount (range (2 * Y)) r := by
        refine card_le_card_of_injOn (fun z => (z.1 + z.2, z.2)) (fun z hz => ?_)
          fun z hz z' hz' h => ?_
        · obtain ⟨h₁, h₂⟩ := mem_product.1 (mem_coe.1 hz)
          obtain ⟨h₁, hr⟩ := mem_filter.1 h₁
          have h₃ := (mem_Icc.1 h₁).2
          have h₄ := mem_range.1 h₂
          refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩, ?_⟩)
          · dsimp only
            omega
          · dsimp only
            omega
          · dsimp only
            rw [Nat.cast_add, add_sub_cancel_right, hr]
        · simp only [Prod.mk.injEq] at h
          exact Prod.ext (by omega) h.2

/-- **From the box to the majorant.** The number of solutions of
$x^2 y^3 \equiv a \pmod{c^3}$ in the box $[1, Y_1] \times [1, Y_2]$, times $Y_1 Y_2$, is at
most the sum of the majorant over the solutions $(t^3 a^{-1}, a t^{-2})$ modulo $c^3$. -/
lemma card_congReps_mul_le (c : ℕ) [NeZero c] (a : (ZMod (c ^ 3))ˣ) (Y₁ Y₂ : ℕ) :
    #(congReps (c ^ 3) (a : ZMod (c ^ 3)) Y₁ Y₂) * (Y₁ * Y₂) ≤
      ∑ t : (ZMod (c ^ 3))ˣ, diffCount (range (2 * Y₁)) (t ^ 3 * a⁻¹).val *
        diffCount (range (2 * Y₂)) (a * (t ^ 2)⁻¹).val := by
  classical
  have hsub : congReps (c ^ 3) (a : ZMod (c ^ 3)) Y₁ Y₂ ⊆
      (univ : Finset (ZMod (c ^ 3))ˣ).biUnion fun t =>
        {x ∈ Icc 1 Y₁ | ((x : ℕ) : ZMod (c ^ 3)) = (t ^ 3 * a⁻¹).val} ×ˢ
          {y ∈ Icc 1 Y₂ | ((y : ℕ) : ZMod (c ^ 3)) = (a * (t ^ 2)⁻¹).val} := by
    intro p hp
    obtain ⟨hx, hy, he⟩ := mem_congReps.1 hp
    obtain ⟨t, ht₁, ht₂⟩ := ((sq_mul_cube_eq_iff_existsUnique_unit a _ _).1 he).exists
    exact mem_biUnion.2 ⟨t, mem_univ _, mem_product.2
      ⟨mem_filter.2 ⟨mem_Icc.2 hx, ht₁⟩, mem_filter.2 ⟨mem_Icc.2 hy, ht₂⟩⟩⟩
  calc #(congReps (c ^ 3) (a : ZMod (c ^ 3)) Y₁ Y₂) * (Y₁ * Y₂)
      ≤ (∑ t : (ZMod (c ^ 3))ˣ,
          #{x ∈ Icc 1 Y₁ | ((x : ℕ) : ZMod (c ^ 3)) = (t ^ 3 * a⁻¹).val} *
            #{y ∈ Icc 1 Y₂ | ((y : ℕ) : ZMod (c ^ 3)) = (a * (t ^ 2)⁻¹).val}) * (Y₁ * Y₂) := by
        refine Nat.mul_le_mul_right _ ((card_le_card hsub).trans (card_biUnion_le.trans_eq ?_))
        simp_rw [card_product]
    _ = ∑ t : (ZMod (c ^ 3))ˣ,
          #{x ∈ Icc 1 Y₁ | ((x : ℕ) : ZMod (c ^ 3)) = (t ^ 3 * a⁻¹).val} * Y₁ *
            (#{y ∈ Icc 1 Y₂ | ((y : ℕ) : ZMod (c ^ 3)) = (a * (t ^ 2)⁻¹).val} * Y₂) := by
        rw [sum_mul]
        exact sum_congr rfl fun t _ => by ring
    _ ≤ _ := sum_le_sum fun t _ => Nat.mul_le_mul (card_filter_mul_le_diffCount _ _)
        (card_filter_mul_le_diffCount _ _)

/-- Orthogonality for a primitive additive character of `ZMod n`. -/
lemma sum_addChar_mul_eq {n : ℕ} [NeZero n] {ψ : AddChar (ZMod n) ℂ} (hψ : ψ.IsPrimitive)
    (b : ZMod n) : ∑ x : ZMod n, ψ (x * b) = if b = 0 then (n : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b hψ, ZMod.card, Nat.cast_ite, Nat.cast_zero]

/-- The squared modulus of the exponential sum $\sum_{j \in J} \psi(h j)$. -/
noncomputable def expSumSq {n : ℕ} (ψ : AddChar (ZMod n) ℂ) (J : Finset ℕ) (h : ZMod n) : ℝ :=
  ‖∑ j ∈ J, ψ (h * j)‖ ^ 2

lemma expSumSq_nonneg {n : ℕ} (ψ : AddChar (ZMod n) ℂ) (J : Finset ℕ) (h : ZMod n) :
    0 ≤ expSumSq ψ J h :=
  sq_nonneg _

lemma ofReal_expSumSq {n : ℕ} [NeZero n] (ψ : AddChar (ZMod n) ℂ) (J : Finset ℕ)
    (h : ZMod n) :
    (expSumSq ψ J h : ℂ) = ∑ p ∈ J ×ˢ J, ψ (h * ((p.1 : ZMod n) - p.2)) := by
  rw [expSumSq, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum, sum_product]
  refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- **The Fourier expansion of the majorant.** The Fourier coefficients of `diffCount J` are
the nonnegative numbers `expSumSq ψ J h`. -/
lemma sum_expSumSq_mul {n : ℕ} [NeZero n] {ψ : AddChar (ZMod n) ℂ} (hψ : ψ.IsPrimitive)
    (J : Finset ℕ) (z : ZMod n) :
    ∑ h : ZMod n, (expSumSq ψ J h : ℂ) * ψ (-(h * z)) = n * diffCount J z := by
  calc ∑ h : ZMod n, (expSumSq ψ J h : ℂ) * ψ (-(h * z))
      = ∑ h : ZMod n, ∑ p ∈ J ×ˢ J, ψ (h * ((p.1 : ZMod n) - p.2 - z)) := by
        refine sum_congr rfl fun h _ => ?_
        rw [ofReal_expSumSq, sum_mul]
        refine sum_congr rfl fun p _ => ?_
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
    _ = ∑ p ∈ J ×ˢ J, ∑ h : ZMod n, ψ (h * ((p.1 : ZMod n) - p.2 - z)) := sum_comm
    _ = ∑ p ∈ J ×ˢ J, if (p.1 : ZMod n) - p.2 = z then (n : ℂ) else 0 :=
        sum_congr rfl fun p _ => by rw [sum_addChar_mul_eq hψ]; simp only [sub_eq_zero]
    _ = n * diffCount J z := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, diffCount]

/-- The Fourier expansion of a product of two majorants. -/
lemma sum_sum_expSumSq_mul {n : ℕ} [NeZero n] {ψ : AddChar (ZMod n) ℂ} (hψ : ψ.IsPrimitive)
    (J₁ J₂ : Finset ℕ) (x y : ZMod n) :
    ∑ h : ZMod n, ∑ k : ZMod n,
        (expSumSq ψ J₁ h : ℂ) * expSumSq ψ J₂ k * ψ (-(h * x + k * y)) =
      (n : ℂ) ^ 2 * (diffCount J₁ x * diffCount J₂ y) := by
  calc ∑ h : ZMod n, ∑ k : ZMod n,
        (expSumSq ψ J₁ h : ℂ) * expSumSq ψ J₂ k * ψ (-(h * x + k * y))
      = (∑ h : ZMod n, (expSumSq ψ J₁ h : ℂ) * ψ (-(h * x))) *
          ∑ k : ZMod n, (expSumSq ψ J₂ k : ℂ) * ψ (-(k * y)) := by
        rw [sum_mul_sum]
        refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
        rw [neg_add, AddChar.map_add_eq_mul]
        ring
    _ = (n : ℂ) ^ 2 * (diffCount J₁ x * diffCount J₂ y) := by
        rw [sum_expSumSq_mul hψ, sum_expSumSq_mul hψ]
        ring

/-- **Differencing a quadratic Gauss sum.** The square of the modulus of
$\sum_s \psi(\beta s + \alpha s^2)$ is $n \sum_d \psi(\beta d + \alpha d^2)$ over the $d$
with $2 \alpha d = 0$. So it is at most $n$ times the number of these $d$. -/
lemma norm_sq_sum_addChar_quadratic_le {n : ℕ} [NeZero n] {ψ : AddChar (ZMod n) ℂ}
    (hψ : ψ.IsPrimitive) (α β : ZMod n) :
    ‖∑ s : ZMod n, ψ (β * s + α * s ^ 2)‖ ^ 2 ≤ n * #{d : ZMod n | 2 * α * d = 0} := by
  have hshift : ∀ s' : ZMod n,
      ∑ s : ZMod n, ψ (β * s + α * s ^ 2) * (starRingEnd ℂ) (ψ (β * s' + α * s' ^ 2)) =
        ∑ d : ZMod n, ψ (β * d + α * d ^ 2) * ψ (s' * (2 * α * d)) := fun s' => by
    rw [← Equiv.sum_comp (Equiv.addRight s')]
    refine sum_congr rfl fun d _ => ?_
    rw [Equiv.coe_addRight, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have key : ((‖∑ s : ZMod n, ψ (β * s + α * s ^ 2)‖ ^ 2 : ℝ) : ℂ) =
      ∑ d : ZMod n, ψ (β * d + α * d ^ 2) * if 2 * α * d = 0 then (n : ℂ) else 0 := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum, sum_comm]
    simp_rw [hshift]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← mul_sum, sum_addChar_mul_eq hψ]
  have h₁ : ‖∑ s : ZMod n, ψ (β * s + α * s ^ 2)‖ ^ 2 =
      ‖((‖∑ s : ZMod n, ψ (β * s + α * s ^ 2)‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  rw [h₁, key]
  refine (norm_sum_le _ _).trans_eq ?_
  calc ∑ d : ZMod n, ‖ψ (β * d + α * d ^ 2) * if 2 * α * d = 0 then (n : ℂ) else 0‖
      = ∑ d : ZMod n, if 2 * α * d = 0 then (n : ℝ) else 0 := by
        refine sum_congr rfl fun d _ => ?_
        rw [norm_mul, AddChar.norm_apply, one_mul]
        split_ifs <;> simp
    _ = n * #{d : ZMod n | 2 * α * d = 0} := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- A quadratic Gauss sum $\sum_s \psi(\beta s + \alpha s^2)$ vanishes unless $\beta$ kills
the kernel of $\alpha$. -/
lemma mul_eq_zero_of_sum_addChar_quadratic_ne_zero {n : ℕ} [NeZero n]
    {ψ : AddChar (ZMod n) ℂ} (hψ : ψ.IsPrimitive) {α β : ZMod n}
    (hG : ∑ s : ZMod n, ψ (β * s + α * s ^ 2) ≠ 0) {d : ZMod n} (hd : α * d = 0) :
    β * d = 0 := by
  by_contra hne
  obtain ⟨r, hr⟩ : ∃ r, ψ (β * d * r) ≠ 1 := by
    obtain ⟨r, hr⟩ := AddChar.ne_one_iff.1 (hψ hne)
    exact ⟨r, by rwa [AddChar.mulShift_apply] at hr⟩
  have hshift : ∑ s : ZMod n, ψ (β * s + α * s ^ 2) =
      ψ (β * d * r) * ∑ s : ZMod n, ψ (β * s + α * s ^ 2) := by
    rw [mul_sum, ← Equiv.sum_comp (Equiv.addRight (d * r))]
    refine sum_congr rfl fun s _ => ?_
    rw [Equiv.coe_addRight, ← AddChar.map_add_eq_mul]
    congr 1
    linear_combination (2 * s * r + d * r ^ 2) * hd
  have h₀ : (1 - ψ (β * d * r)) * ∑ s : ZMod n, ψ (β * s + α * s ^ 2) = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact hG ((mul_eq_zero.1 h₀).resolve_left (sub_ne_zero.2 (Ne.symm hr)))

/-- The quadratic Gauss sum produced by the substitution $t \mapsto t (1 + c s)$ at the
solution $(u, v)$ and the frequencies $(h, k)$: the sum of
$\psi(-c (3 h u - 2 k v) s - 3 c^2 (h u + k v) s^2)$ over $s$ modulo $c^3$. -/
noncomputable def twistSum {c : ℕ} [NeZero c] (ψ : AddChar (ZMod (c ^ 3)) ℂ)
    (u v h k : ZMod (c ^ 3)) : ℂ :=
  ∑ s : ZMod (c ^ 3),
    ψ (-(c * (3 * h * u - 2 * k * v)) * s + -(3 * c ^ 2 * (h * u + k * v)) * s ^ 2)

/-- The phase at the solution $(u (1 + c s)^3, v (1 - c s + c^2 s^2)^2)$ is quadratic in $s$,
because $c^3 = 0$. -/
lemma sum_addChar_neg_eq_mul_twistSum {c : ℕ} [NeZero c] (ψ : AddChar (ZMod (c ^ 3)) ℂ)
    (u v h k : ZMod (c ^ 3)) :
    ∑ s : ZMod (c ^ 3), ψ (-(h * (u * (1 + (c : ZMod (c ^ 3)) * s) ^ 3) +
        k * (v * (1 - (c : ZMod (c ^ 3)) * s + (c : ZMod (c ^ 3)) ^ 2 * s ^ 2) ^ 2))) =
      ψ (-(h * u + k * v)) * twistSum ψ u v h k := by
  rw [twistSum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  linear_combination (-(h * u * s ^ 3 - 2 * k * v * s ^ 3 + k * v * c * s ^ 4)) *
    natCast_pow_three_eq_zero c

/-- **Completion and averaging.** Let $(x_t, y_t)$ be a family of points indexed by the units
$t$ modulo $c^3$ such that $t \mapsto t (1 + c s)$ multiplies $x_t$ by $(1 + c s)^3$ and $y_t$
by $(1 + c s)^{-2}$. Expand the majorant in characters and average over $s$ modulo $c^3$.
Then $c^9$ times the sum of the majorant over the family is a sum of the Gauss sums
`twistSum` with the nonnegative weights `expSumSq`. -/
lemma sum_diffCount_mul_diffCount_eq {c : ℕ} [NeZero c] {ψ : AddChar (ZMod (c ^ 3)) ℂ}
    (hψ : ψ.IsPrimitive) (J₁ J₂ : Finset ℕ) {x y : (ZMod (c ^ 3))ˣ → ZMod (c ^ 3)}
    (hx : ∀ t s, x (t * oneAddMul c s) = x t * (1 + (c : ZMod (c ^ 3)) * s) ^ 3)
    (hy : ∀ t s, y (t * oneAddMul c s) =
      y t * (1 - (c : ZMod (c ^ 3)) * s + (c : ZMod (c ^ 3)) ^ 2 * s ^ 2) ^ 2) :
    (((c ^ 3) ^ 3 * ∑ t, diffCount J₁ (x t) * diffCount J₂ (y t) : ℕ) : ℂ) =
      ∑ t, ∑ h : ZMod (c ^ 3), ∑ k : ZMod (c ^ 3), (expSumSq ψ J₁ h : ℂ) * expSumSq ψ J₂ k *
        (ψ (-(h * x t + k * y t)) * twistSum ψ (x t) (y t) h k) := by
  have hinv : ∀ s : ZMod (c ^ 3),
      ∑ t, ∑ h : ZMod (c ^ 3), ∑ k : ZMod (c ^ 3), (expSumSq ψ J₁ h : ℂ) * expSumSq ψ J₂ k *
        ψ (-(h * (x t * (1 + (c : ZMod (c ^ 3)) * s) ^ 3) +
          k * (y t * (1 - (c : ZMod (c ^ 3)) * s + (c : ZMod (c ^ 3)) ^ 2 * s ^ 2) ^ 2))) =
      ∑ t, ∑ h : ZMod (c ^ 3), ∑ k : ZMod (c ^ 3), (expSumSq ψ J₁ h : ℂ) * expSumSq ψ J₂ k *
        ψ (-(h * x t + k * y t)) := fun s =>
    Fintype.sum_equiv (Equiv.mulRight (oneAddMul c s)) _
      (fun t => ∑ h : ZMod (c ^ 3), ∑ k : ZMod (c ^ 3),
        (expSumSq ψ J₁ h : ℂ) * expSumSq ψ J₂ k * ψ (-(h * x t + k * y t)))
      fun t => by rw [Equiv.coe_mulRight, hx, hy]
  calc (((c ^ 3) ^ 3 * ∑ t, diffCount J₁ (x t) * diffCount J₂ (y t) : ℕ) : ℂ)
      = ((c ^ 3 : ℕ) : ℂ) * ∑ t, ∑ h : ZMod (c ^ 3), ∑ k : ZMod (c ^ 3),
          (expSumSq ψ J₁ h : ℂ) * expSumSq ψ J₂ k * ψ (-(h * x t + k * y t)) := by
        simp_rw [sum_sum_expSumSq_mul hψ]
        rw [← mul_sum]
        push_cast
        ring
    _ = ∑ s : ZMod (c ^ 3), ∑ t, ∑ h : ZMod (c ^ 3), ∑ k : ZMod (c ^ 3),
          (expSumSq ψ J₁ h : ℂ) * expSumSq ψ J₂ k *
            ψ (-(h * (x t * (1 + (c : ZMod (c ^ 3)) * s) ^ 3) + k * (y t *
              (1 - (c : ZMod (c ^ 3)) * s + (c : ZMod (c ^ 3)) ^ 2 * s ^ 2) ^ 2))) := by
        simp_rw [hinv]
        rw [sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    _ = ∑ t, ∑ s : ZMod (c ^ 3), ∑ h : ZMod (c ^ 3), ∑ k : ZMod (c ^ 3),
          (expSumSq ψ J₁ h : ℂ) * expSumSq ψ J₂ k *
            ψ (-(h * (x t * (1 + (c : ZMod (c ^ 3)) * s) ^ 3) + k * (y t *
              (1 - (c : ZMod (c ^ 3)) * s + (c : ZMod (c ^ 3)) ^ 2 * s ^ 2) ^ 2))) := sum_comm
    _ = ∑ t, ∑ h : ZMod (c ^ 3), ∑ k : ZMod (c ^ 3), (expSumSq ψ J₁ h : ℂ) * expSumSq ψ J₂ k *
          (ψ (-(h * x t + k * y t)) * twistSum ψ (x t) (y t) h k) := by
        refine sum_congr rfl fun t _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun h _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [← mul_sum, sum_addChar_neg_eq_mul_twistSum]

/-- The inequality form of `sum_diffCount_mul_diffCount_eq`. -/
lemma sum_diffCount_mul_diffCount_le {c : ℕ} [NeZero c] {ψ : AddChar (ZMod (c ^ 3)) ℂ}
    (hψ : ψ.IsPrimitive) (J₁ J₂ : Finset ℕ) {x y : (ZMod (c ^ 3))ˣ → ZMod (c ^ 3)}
    (hx : ∀ t s, x (t * oneAddMul c s) = x t * (1 + (c : ZMod (c ^ 3)) * s) ^ 3)
    (hy : ∀ t s, y (t * oneAddMul c s) =
      y t * (1 - (c : ZMod (c ^ 3)) * s + (c : ZMod (c ^ 3)) ^ 2 * s ^ 2) ^ 2) :
    (((c ^ 3) ^ 3 * ∑ t, diffCount J₁ (x t) * diffCount J₂ (y t) : ℕ) : ℝ) ≤
      ∑ t, ∑ h : ZMod (c ^ 3), ∑ k : ZMod (c ^ 3),
        expSumSq ψ J₁ h * expSumSq ψ J₂ k * ‖twistSum ψ (x t) (y t) h k‖ := by
  calc (((c ^ 3) ^ 3 * ∑ t, diffCount J₁ (x t) * diffCount J₂ (y t) : ℕ) : ℝ)
      = ‖(((c ^ 3) ^ 3 * ∑ t, diffCount J₁ (x t) * diffCount J₂ (y t) : ℕ) : ℂ)‖ :=
        (Complex.norm_natCast _).symm
    _ = ‖∑ t, ∑ h : ZMod (c ^ 3), ∑ k : ZMod (c ^ 3), (expSumSq ψ J₁ h : ℂ) * expSumSq ψ J₂ k *
          (ψ (-(h * x t + k * y t)) * twistSum ψ (x t) (y t) h k)‖ := by
        rw [sum_diffCount_mul_diffCount_eq hψ J₁ J₂ hx hy]
    _ ≤ ∑ t, ∑ h : ZMod (c ^ 3), ∑ k : ZMod (c ^ 3), ‖(expSumSq ψ J₁ h : ℂ) * expSumSq ψ J₂ k *
          (ψ (-(h * x t + k * y t)) * twistSum ψ (x t) (y t) h k)‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun t _ => (norm_sum_le _ _).trans
          (sum_le_sum fun h _ => norm_sum_le _ _))
    _ = ∑ t, ∑ h : ZMod (c ^ 3), ∑ k : ZMod (c ^ 3),
          expSumSq ψ J₁ h * expSumSq ψ J₂ k * ‖twistSum ψ (x t) (y t) h k‖ := by
        refine sum_congr rfl fun t _ => sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
        rw [norm_mul, norm_mul, norm_mul, AddChar.norm_apply, one_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (expSumSq_nonneg ψ J₁ h),
          Real.norm_of_nonneg (expSumSq_nonneg ψ J₂ k)]

/-- Multiplication by a divisor $m$ of $n$ on `ZMod n` has fibres with at most $m$
elements. -/
lemma card_filter_natCast_mul_eq_le {n : ℕ} [NeZero n] {m : ℕ} (hm : m ∣ n) (x : ZMod n) :
    #{r : ZMod n | (m : ZMod n) * r = x} ≤ m := by
  obtain ⟨m', rfl⟩ := hm
  have hm0 : m ≠ 0 := fun h => NeZero.ne (m * m') (by rw [h, zero_mul])
  refine (card_le_card_of_injOn (t := range m) (fun r => r.val / m') (fun r _ => ?_)
    fun r hr r' hr' h => ?_).trans_eq (card_range m)
  · exact mem_coe.2 (mem_range.2 (Nat.div_lt_of_lt_mul (r.val_lt.trans_eq (mul_comm m m'))))
  · have hr := (mem_filter.1 (mem_coe.1 hr)).2
    have hr' := (mem_filter.1 (mem_coe.1 hr')).2
    have e : ((m * r.val : ℕ) : ZMod (m * m')) = ((m * r'.val : ℕ) : ZMod (m * m')) := by
      rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hr, hr']
    have hmod : r.val % m' = r'.val % m' :=
      Nat.ModEq.mul_left_cancel' hm0 ((ZMod.natCast_eq_natCast_iff _ _ _).1 e)
    have hdiv : r.val / m' = r'.val / m' := h
    refine ZMod.val_injective _ ?_
    calc r.val = m' * (r.val / m') + r.val % m' := (Nat.div_add_mod _ _).symm
      _ = m' * (r'.val / m') + r'.val % m' := by rw [hdiv, hmod]
      _ = r'.val := Nat.div_add_mod _ _

/-- For $e = \gcd(\delta, c)$, the product $c^2 (c / e)\, \delta$ vanishes modulo $c^3$. -/
lemma natCast_mul_div_gcd_mul_eq_zero {c : ℕ} [NeZero c] (δ : ZMod (c ^ 3)) :
    ((c ^ 2 * (c / δ.val.gcd c) : ℕ) : ZMod (c ^ 3)) * δ = 0 := by
  have h₁ : c / δ.val.gcd c * δ.val.gcd c = c := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have h₂ : δ.val / δ.val.gcd c * δ.val.gcd c = δ.val :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have h : ((c ^ 2 * (c / δ.val.gcd c) * δ.val : ℕ) : ZMod (c ^ 3)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    refine ⟨δ.val / δ.val.gcd c, ?_⟩
    calc c ^ 2 * (c / δ.val.gcd c) * δ.val
        = c ^ 2 * (c / δ.val.gcd c) * (δ.val / δ.val.gcd c * δ.val.gcd c) := by rw [h₂]
      _ = c ^ 2 * (c / δ.val.gcd c * δ.val.gcd c) * (δ.val / δ.val.gcd c) := by ring
      _ = c ^ 3 * (δ.val / δ.val.gcd c) := by
          rw [h₁]
          ring
  rwa [Nat.cast_mul, ZMod.natCast_zmod_val] at h

/-- **The Gauss sum: its size.** Let $\gcd(c, 6) = 1$ and $e = \gcd(h u + k v, c)$. Then the
square of the modulus of `twistSum` is at most $c^5 e$. The proof uses differencing, not the
evaluation of Gauss sums. -/
lemma norm_twistSum_sq_le {c : ℕ} [NeZero c] {ψ : AddChar (ZMod (c ^ 3)) ℂ}
    (hψ : ψ.IsPrimitive) (hc : c.Coprime 6) (u v h k : ZMod (c ^ 3)) :
    ‖twistSum ψ u v h k‖ ^ 2 ≤ (c : ℝ) ^ 5 * ((h * u + k * v).val.gcd c : ℕ) := by
  have h6 : IsUnit ((6 : ℕ) : ZMod (c ^ 3)) :=
    (ZMod.isUnit_iff_coprime 6 (c ^ 3)).2 (hc.symm.pow_right 3)
  rw [twistSum]
  generalize h * u + k * v = δ
  generalize -((c : ZMod (c ^ 3)) * (3 * h * u - 2 * k * v)) = β
  have hbez : ((δ.val.gcd c : ℕ) : ZMod (c ^ 3)) =
      δ * (Nat.gcdA δ.val c : ZMod (c ^ 3)) + c * (Nat.gcdB δ.val c : ZMod (c ^ 3)) := by
    have h₁ := congrArg (Int.cast : ℤ → ZMod (c ^ 3)) (Nat.gcd_eq_gcd_ab δ.val c)
    push_cast at h₁
    rwa [ZMod.natCast_zmod_val] at h₁
  have hsub : #{d : ZMod (c ^ 3) | 2 * -(3 * (c : ZMod (c ^ 3)) ^ 2 * δ) * d = 0} ≤
      c ^ 2 * δ.val.gcd c := by
    refine (card_le_card fun d hd => ?_).trans (card_filter_natCast_mul_eq_le
      (m := c ^ 2 * δ.val.gcd c) ⟨c / δ.val.gcd c, ?_⟩ 0)
    · rw [mem_filter] at hd ⊢
      have h₁ : ((6 : ℕ) : ZMod (c ^ 3)) * ((c : ZMod (c ^ 3)) ^ 2 * δ * d) = 0 := by
        push_cast
        linear_combination -hd.2
      have h₂ := h6.mul_right_eq_zero.1 h₁
      refine ⟨mem_univ _, ?_⟩
      rw [Nat.cast_mul, Nat.cast_pow, hbez]
      linear_combination (Nat.gcdA δ.val c : ZMod (c ^ 3)) * h₂ +
        (Nat.gcdB δ.val c : ZMod (c ^ 3)) * d * natCast_pow_three_eq_zero c
    · rw [mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
      ring
  calc ‖∑ s : ZMod (c ^ 3), ψ (β * s + -(3 * (c : ZMod (c ^ 3)) ^ 2 * δ) * s ^ 2)‖ ^ 2
      ≤ ((c ^ 3 : ℕ) : ℝ) *
        #{d : ZMod (c ^ 3) | 2 * -(3 * (c : ZMod (c ^ 3)) ^ 2 * δ) * d = 0} :=
        norm_sq_sum_addChar_quadratic_le hψ _ _
    _ ≤ ((c ^ 3 : ℕ) : ℝ) * ((c ^ 2 * δ.val.gcd c : ℕ) : ℝ) := by gcongr
    _ = (c : ℝ) ^ 5 * (δ.val.gcd c : ℕ) := by
        push_cast
        ring

/-- **The Gauss sum: its support.** Let $e = \gcd(h u + k v, c)$. If `twistSum` does not
vanish, then $c\, (c / e)\, (3 h u - 2 k v) = 0$ modulo $c^3$, so $c e \mid 3 h u - 2 k v$. -/
lemma natCast_mul_eq_zero_of_twistSum_ne_zero {c : ℕ} [NeZero c]
    {ψ : AddChar (ZMod (c ^ 3)) ℂ} (hψ : ψ.IsPrimitive) {u v h k : ZMod (c ^ 3)}
    (hG : twistSum ψ u v h k ≠ 0) :
    ((c * (c / (h * u + k * v).val.gcd c) : ℕ) : ZMod (c ^ 3)) * (3 * h * u - 2 * k * v) =
      0 := by
  have h₀ := natCast_mul_div_gcd_mul_eq_zero (h * u + k * v)
  have h₁ := mul_eq_zero_of_sum_addChar_quadratic_ne_zero hψ hG
    (d := ((c / (h * u + k * v).val.gcd c : ℕ) : ZMod (c ^ 3))) (by
      rw [Nat.cast_mul, Nat.cast_pow] at h₀
      linear_combination (-3) * h₀)
  rw [Nat.cast_mul]
  linear_combination -h₁

/-- The dual lattice of level $e$ at the solution $(u, v)$: the frequencies $(h, k)$ modulo
$c^3$ with $e \mid h$ and $c e \mid 3 h u - 2 k v$. -/
def dualLattice (c e : ℕ) [NeZero c] (u v : ZMod (c ^ 3)) :
    Finset (ZMod (c ^ 3) × ZMod (c ^ 3)) :=
  {p | ((c ^ 2 * (c / e) : ℕ) : ZMod (c ^ 3)) * p.1 = 0 ∧
    ((c * (c / e) : ℕ) : ZMod (c ^ 3)) * (3 * p.1 * u - 2 * p.2 * v) = 0}

/-- **The Gauss sum bound.** Let $\gcd(c, 30) = 1$, let $u$ be a unit and let
$e = \gcd(h u + k v, c)$. Then `twistSum` has modulus at most $(c^5 e)^{1/2}$, and it vanishes
unless $(h, k)$ lies in the dual lattice of level $e$. -/
lemma norm_twistSum_le {c : ℕ} [NeZero c] {ψ : AddChar (ZMod (c ^ 3)) ℂ} (hψ : ψ.IsPrimitive)
    (hc : c.Coprime 30) {u : ZMod (c ^ 3)} (hu : IsUnit u) (v h k : ZMod (c ^ 3)) :
    ‖twistSum ψ u v h k‖ ≤
      ∑ e ∈ c.divisors, if (h, k) ∈ dualLattice c e u v then √((c : ℝ) ^ 5 * e) else 0 := by
  have hnn : ∀ e ∈ c.divisors,
      (0 : ℝ) ≤ if (h, k) ∈ dualLattice c e u v then √((c : ℝ) ^ 5 * e) else 0 := fun e _ => by
    split_ifs <;> positivity
  rcases eq_or_ne (twistSum ψ u v h k) 0 with h0 | h0
  · rw [h0, norm_zero]
    exact sum_nonneg hnn
  have h5 : IsUnit ((5 : ℕ) : ZMod (c ^ 3)) := (ZMod.isUnit_iff_coprime 5 (c ^ 3)).2
    ((Nat.Coprime.coprime_dvd_right (by norm_num : 5 ∣ 30) hc).symm.pow_right 3)
  have hγ := natCast_mul_eq_zero_of_twistSum_ne_zero hψ h0
  have hδ := natCast_mul_div_gcd_mul_eq_zero (h * u + k * v)
  have hmem : (h, k) ∈ dualLattice c ((h * u + k * v).val.gcd c) u v := by
    rw [dualLattice, mem_filter]
    refine ⟨mem_univ _, ?_, hγ⟩
    have h₁ : ((c ^ 2 * (c / (h * u + k * v).val.gcd c) : ℕ) : ZMod (c ^ 3)) * h *
        (((5 : ℕ) : ZMod (c ^ 3)) * u) = 0 := by
      rw [Nat.cast_mul] at hγ
      rw [Nat.cast_mul, Nat.cast_pow] at hδ ⊢
      rw [Nat.cast_ofNat]
      linear_combination 2 * hδ + (c : ZMod (c ^ 3)) * hγ
    exact (h5.mul hu).mul_left_eq_zero.1 h₁
  calc ‖twistSum ψ u v h k‖ ≤ √((c : ℝ) ^ 5 * ((h * u + k * v).val.gcd c : ℕ)) :=
        (le_abs_self _).trans (Real.abs_le_sqrt (norm_twistSum_sq_le hψ
          (Nat.Coprime.coprime_dvd_right (by norm_num : 6 ∣ 30) hc) u v h k))
    _ = if (h, k) ∈ dualLattice c ((h * u + k * v).val.gcd c) u v then
          √((c : ℝ) ^ 5 * ((h * u + k * v).val.gcd c : ℕ)) else 0 := (ite_eq_left hmem).symm
    _ ≤ _ := single_le_sum hnn (Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, NeZero.ne c⟩)

/-- An interval of length $L$ contains at most $L / m + 1$ elements of a class modulo $m$. -/
lemma card_filter_range_modEq_le (L j : ℕ) {m : ℕ} (hm : 0 < m) :
    #{j' ∈ range L | j' ≡ j [MOD m]} ≤ L / m + 1 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card L hm j]
  split_ifs <;> omega

/-- **Counting the dual lattice.** Let $m \mid n$. The triples $(r, j, j')$ with
$j, j' < L$ and $j - j' \equiv r m \pmod n$ number at most $L (L + m)$: the number $j'$ lies
in the class of $j$ modulo $m$, and then there are at most $m$ values of $r$. -/
lemma sum_diffCount_mul_le {n : ℕ} [NeZero n] {m : ℕ} (hm : m ∣ n) (L : ℕ) :
    ∑ r : ZMod n, diffCount (range L) (r * (m : ZMod n)) ≤ L * (L + m) := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => NeZero.ne n (by simpa [h] using hm)
  calc ∑ r : ZMod n, diffCount (range L) (r * (m : ZMod n))
      = ∑ p ∈ range L ×ˢ range L, #{r : ZMod n | (p.1 : ZMod n) - p.2 = r * (m : ZMod n)} := by
        simp_rw [diffCount, card_filter]
        exact sum_comm
    _ ≤ ∑ p ∈ range L ×ˢ range L, if p.2 ≡ p.1 [MOD m] then m else 0 := by
        refine sum_le_sum fun p _ => ?_
        split_ifs with hp
        · refine (card_le_card fun r hr => ?_).trans
            (card_filter_natCast_mul_eq_le hm ((p.1 : ZMod n) - p.2))
          rw [mem_filter] at hr ⊢
          exact ⟨mem_univ _, (mul_comm _ _).trans hr.2.symm⟩
        · rw [Nat.le_zero, Finset.card_eq_zero, filter_eq_empty_iff]
          intro r _ hr
          refine hp ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_)
          have h₁ := congrArg (ZMod.castHom hm (ZMod m)) hr
          simp only [map_sub, map_mul, map_natCast, ZMod.natCast_self, mul_zero] at h₁
          exact (sub_eq_zero.1 h₁).symm
    _ = ∑ j ∈ range L, m * #{j' ∈ range L | j' ≡ j [MOD m]} := by
        rw [sum_product]
        refine sum_congr rfl fun j _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ _j ∈ range L, m * (L / m + 1) :=
        sum_le_sum fun j _ => Nat.mul_le_mul_left _ (card_filter_range_modEq_le L j hm0)
    _ ≤ L * (L + m) := by
        rw [sum_const, card_range, smul_eq_mul, mul_add, mul_one]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_div_le L m) _)

/-- **The dual sum.** Let $m \mid n$. The sum of the weights `expSumSq ψ (range L) k` over
the frequencies $k$ with $m k = \kappa$ is at most $L (L + m)$. For $\kappa = 0$ these $k$
form the lattice dual to the multiples of $m$. -/
lemma sum_expSumSq_filter_le {n : ℕ} [NeZero n] {ψ : AddChar (ZMod n) ℂ} (hψ : ψ.IsPrimitive)
    {m : ℕ} (hm : m ∣ n) (κ : ZMod n) (L : ℕ) :
    ∑ k : ZMod n, (if (m : ZMod n) * k = κ then expSumSq ψ (range L) k else 0) ≤
      (L * (L + m) : ℕ) := by
  have key : (n : ℂ) * ((∑ k : ZMod n,
      (if (m : ZMod n) * k = κ then expSumSq ψ (range L) k else 0) : ℝ) : ℂ) =
        n * ∑ r : ZMod n, ψ (r * κ) * diffCount (range L) (r * (m : ZMod n)) := by
    calc (n : ℂ) * ((∑ k : ZMod n,
          (if (m : ZMod n) * k = κ then expSumSq ψ (range L) k else 0) : ℝ) : ℂ)
        = ∑ k : ZMod n, (∑ r : ZMod n, ψ (r * (κ - m * k))) * (expSumSq ψ (range L) k : ℂ) := by
          rw [Complex.ofReal_sum, mul_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [sum_addChar_mul_eq hψ]
          simp only [sub_eq_zero, eq_comm (a := κ)]
          split_ifs <;> simp
      _ = ∑ r : ZMod n, ψ (r * κ) *
            ∑ k : ZMod n, (expSumSq ψ (range L) k : ℂ) * ψ (-(k * (r * (m : ZMod n)))) := by
          simp_rw [sum_mul, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun r _ => sum_congr rfl fun k _ => ?_
          rw [mul_left_comm, ← AddChar.map_add_eq_mul, mul_comm]
          congr 2
          ring
      _ = n * ∑ r : ZMod n, ψ (r * κ) * diffCount (range L) (r * (m : ZMod n)) := by
          simp_rw [sum_expSumSq_mul hψ]
          rw [mul_sum]
          refine sum_congr rfl fun r _ => ?_
          ring
  have h₂ := mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)) key
  have hnn : 0 ≤ ∑ k : ZMod n, (if (m : ZMod n) * k = κ then expSumSq ψ (range L) k else 0) :=
    sum_nonneg fun k _ => by
      split_ifs
      · exact expSumSq_nonneg ψ _ k
      · exact le_rfl
  calc ∑ k : ZMod n, (if (m : ZMod n) * k = κ then expSumSq ψ (range L) k else 0)
      = ‖((∑ k : ZMod n,
          (if (m : ZMod n) * k = κ then expSumSq ψ (range L) k else 0) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    _ = ‖∑ r : ZMod n, ψ (r * κ) * diffCount (range L) (r * (m : ZMod n))‖ := by rw [h₂]
    _ ≤ ∑ r : ZMod n, ‖ψ (r * κ) * diffCount (range L) (r * (m : ZMod n))‖ := norm_sum_le _ _
    _ = ((∑ r : ZMod n, diffCount (range L) (r * (m : ZMod n)) : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [norm_mul, AddChar.norm_apply, one_mul, Complex.norm_natCast]
    _ ≤ (L * (L + m) : ℕ) := by exact_mod_cast sum_diffCount_mul_le hm L

/-- **The dual sum over a dual lattice.** Let $c$ be odd, let $e \mid c$ and let $v$ be a
unit. The sum of the weights `expSumSq` over the dual lattice of level $e$ is at most
$L_1 (L_1 + c^3 / e)\, L_2 (L_2 + c^2 / e)$: the first coordinate lies in the lattice
$e \mid h$, and it determines the second coordinate modulo $c e$. -/
lemma sum_dualLattice_le {c : ℕ} [NeZero c] {ψ : AddChar (ZMod (c ^ 3)) ℂ} (hψ : ψ.IsPrimitive)
    (hc : c.Coprime 2) {e : ℕ} (he : e ∣ c) (u : ZMod (c ^ 3)) {v : ZMod (c ^ 3)}
    (hv : IsUnit v) (L₁ L₂ : ℕ) :
    ∑ p ∈ dualLattice c e u v, expSumSq ψ (range L₁) p.1 * expSumSq ψ (range L₂) p.2 ≤
      ((L₁ * (L₁ + c ^ 2 * (c / e)) : ℕ) : ℝ) * ((L₂ * (L₂ + c * (c / e)) : ℕ) : ℝ) := by
  have h2 : IsUnit ((2 : ℕ) : ZMod (c ^ 3)) :=
    (ZMod.isUnit_iff_coprime 2 (c ^ 3)).2 (hc.symm.pow_right 3)
  obtain ⟨w, hw⟩ := h2.mul hv
  rw [Nat.cast_ofNat] at hw
  have hw' : (w : ZMod (c ^ 3)) * ↑w⁻¹ = 1 := Units.mul_inv w
  have hd₁ : c ^ 2 * (c / e) ∣ c ^ 3 :=
    ⟨e, by rw [mul_assoc, Nat.div_mul_cancel he]; ring⟩
  have hd₂ : c * (c / e) ∣ c ^ 3 :=
    ⟨c * e, by rw [mul_mul_mul_comm, Nat.div_mul_cancel he]; ring⟩
  have hinner : ∀ h : ZMod (c ^ 3), ∑ k : ZMod (c ^ 3),
      (if ((c * (c / e) : ℕ) : ZMod (c ^ 3)) * (3 * h * u - 2 * k * v) = 0 then
        expSumSq ψ (range L₂) k else 0) ≤ ((L₂ * (L₂ + c * (c / e)) : ℕ) : ℝ) := by
    intro h
    refine (le_of_eq ?_).trans (sum_expSumSq_filter_le hψ hd₂
      (((c * (c / e) : ℕ) : ZMod (c ^ 3)) * (3 * h * u) * ↑w⁻¹) L₂)
    refine sum_congr rfl fun k _ => if_congr ?_ rfl rfl
    constructor <;> intro H
    · linear_combination (-(↑w⁻¹ : ZMod (c ^ 3))) * H -
        (((c * (c / e) : ℕ) : ZMod (c ^ 3)) * k) * hw' +
          (((c * (c / e) : ℕ) : ZMod (c ^ 3)) * k * ↑w⁻¹) * hw
    · linear_combination (-(w : ZMod (c ^ 3))) * H -
        (3 * ((c * (c / e) : ℕ) : ZMod (c ^ 3)) * h * u) * hw' +
          (((c * (c / e) : ℕ) : ZMod (c ^ 3)) * k) * hw
  calc ∑ p ∈ dualLattice c e u v, expSumSq ψ (range L₁) p.1 * expSumSq ψ (range L₂) p.2
      = ∑ h : ZMod (c ^ 3), ∑ k : ZMod (c ^ 3),
          if ((c ^ 2 * (c / e) : ℕ) : ZMod (c ^ 3)) * h = 0 ∧
            ((c * (c / e) : ℕ) : ZMod (c ^ 3)) * (3 * h * u - 2 * k * v) = 0 then
              expSumSq ψ (range L₁) h * expSumSq ψ (range L₂) k else 0 := by
        rw [dualLattice, sum_filter, Fintype.sum_prod_type]
    _ = ∑ h : ZMod (c ^ 3),
          (if ((c ^ 2 * (c / e) : ℕ) : ZMod (c ^ 3)) * h = 0 then expSumSq ψ (range L₁) h
            else 0) * ∑ k : ZMod (c ^ 3),
              (if ((c * (c / e) : ℕ) : ZMod (c ^ 3)) * (3 * h * u - 2 * k * v) = 0 then
                expSumSq ψ (range L₂) k else 0) := by
        refine sum_congr rfl fun h _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        by_cases hA : ((c ^ 2 * (c / e) : ℕ) : ZMod (c ^ 3)) * h = 0
        · simp only [hA, true_and, reduceIte, mul_ite, mul_zero]
        · simp only [hA, false_and, reduceIte, zero_mul]
    _ ≤ ∑ h : ZMod (c ^ 3),
          (if ((c ^ 2 * (c / e) : ℕ) : ZMod (c ^ 3)) * h = 0 then expSumSq ψ (range L₁) h
            else 0) * ((L₂ * (L₂ + c * (c / e)) : ℕ) : ℝ) := by
        refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hinner h) ?_
        split_ifs
        · exact expSumSq_nonneg ψ _ h
        · exact le_rfl
    _ = (∑ h : ZMod (c ^ 3),
          if ((c ^ 2 * (c / e) : ℕ) : ZMod (c ^ 3)) * h = 0 then expSumSq ψ (range L₁) h
            else 0) * ((L₂ * (L₂ + c * (c / e)) : ℕ) : ℝ) := (sum_mul _ _ _).symm
    _ ≤ ((L₁ * (L₁ + c ^ 2 * (c / e)) : ℕ) : ℝ) * ((L₂ * (L₂ + c * (c / e)) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (sum_expSumSq_filter_le hψ hd₁ 0 L₁) (Nat.cast_nonneg _)

/-- **The completed count.** `CompletionBound 4` holds. Let $c$ be coprime to $30$ and let
$a$ be a unit modulo $c^3$. The solutions modulo $c^3$ are $(t^3 a^{-1}, a t^{-2})$. Majorize
the box by `diffCount`, expand in characters and average over $t \mapsto t (1 + c s)$
(`sum_diffCount_mul_diffCount_le`). The Gauss sums have modulus at most $(c^5 e)^{1/2}$ and
live on the dual lattice of level $e \mid c$ (`norm_twistSum_le`). The weights sum to at most
$2 Y_1 (2 Y_1 + c^3 / e) \cdot 2 Y_2 (2 Y_2 + c^2 / e)$ over this lattice
(`sum_dualLattice_le`). The proof does not use that $c$ is squarefree. -/
theorem completionBound_four : CompletionBound 4 := by
  intro c hc hc30 a Y₁ Y₂
  have : NeZero c := ⟨hc.ne_zero⟩
  have hc0 : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc.ne_zero
  rcases Nat.eq_zero_or_pos (Y₁ * Y₂) with h0 | hpos
  · have hempty : congReps (c ^ 3) (a : ZMod (c ^ 3)) Y₁ Y₂ = ∅ := by
      rcases Nat.mul_eq_zero.1 h0 with h | h <;> simp [congReps, h]
    rw [hempty, card_empty, Nat.cast_zero]
    positivity
  have hY : (0 : ℝ) < (Y₁ : ℝ) * Y₂ := by exact_mod_cast hpos
  have hψ := ZMod.isPrimitive_stdAddChar (c ^ 3)
  generalize ZMod.stdAddChar (N := c ^ 3) = ψ at hψ
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, ∀ e, B e = √((c : ℝ) ^ 5 * e) *
      (((2 * Y₁ * (2 * Y₁ + c ^ 2 * (c / e)) : ℕ) : ℝ) *
        ((2 * Y₂ * (2 * Y₂ + c * (c / e)) : ℕ) : ℝ)) := ⟨_, fun _ => rfl⟩
  have hB0 : ∀ e, 0 ≤ B e := fun e => by
    rw [hB]
    positivity
  -- The Gauss sums at one solution.
  have hfib : ∀ t : (ZMod (c ^ 3))ˣ, ∑ h : ZMod (c ^ 3), ∑ k : ZMod (c ^ 3),
      expSumSq ψ (range (2 * Y₁)) h * expSumSq ψ (range (2 * Y₂)) k *
        ‖twistSum ψ (t ^ 3 * a⁻¹).val (a * (t ^ 2)⁻¹).val h k‖ ≤ ∑ e ∈ c.divisors, B e := by
    intro t
    have hu : IsUnit (t ^ 3 * a⁻¹).val := Units.isUnit _
    have hv : IsUnit (a * (t ^ 2)⁻¹).val := Units.isUnit _
    generalize (t ^ 3 * a⁻¹).val = u at hu ⊢
    generalize (a * (t ^ 2)⁻¹).val = v at hv ⊢
    have hmem : ∀ e, ∑ p ∈ dualLattice c e u v,
        √((c : ℝ) ^ 5 * e) * (expSumSq ψ (range (2 * Y₁)) p.1 * expSumSq ψ (range (2 * Y₂)) p.2) =
      ∑ p : ZMod (c ^ 3) × ZMod (c ^ 3), if p ∈ dualLattice c e u v then
        √((c : ℝ) ^ 5 * e) * (expSumSq ψ (range (2 * Y₁)) p.1 * expSumSq ψ (range (2 * Y₂)) p.2)
          else 0 := fun e => by
      rw [sum_ite_mem, univ_inter]
    calc ∑ h : ZMod (c ^ 3), ∑ k : ZMod (c ^ 3),
          expSumSq ψ (range (2 * Y₁)) h * expSumSq ψ (range (2 * Y₂)) k * ‖twistSum ψ u v h k‖
        ≤ ∑ h : ZMod (c ^ 3), ∑ k : ZMod (c ^ 3),
          expSumSq ψ (range (2 * Y₁)) h * expSumSq ψ (range (2 * Y₂)) k *
            ∑ e ∈ c.divisors, if (h, k) ∈ dualLattice c e u v then √((c : ℝ) ^ 5 * e) else 0 :=
          sum_le_sum fun h _ => sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (norm_twistSum_le hψ hc30 hu v h k)
            (mul_nonneg (expSumSq_nonneg ψ _ h) (expSumSq_nonneg ψ _ k))
      _ = ∑ e ∈ c.divisors, √((c : ℝ) ^ 5 * e) * ∑ p ∈ dualLattice c e u v,
            expSumSq ψ (range (2 * Y₁)) p.1 * expSumSq ψ (range (2 * Y₂)) p.2 := by
          rw [← Fintype.sum_prod_type']
          simp_rw [mul_sum, hmem]
          rw [sum_comm]
          refine sum_congr rfl fun e _ => sum_congr rfl fun p _ => ?_
          simp only [Prod.mk.eta, mul_ite, mul_zero]
          refine if_congr Iff.rfl (mul_comm _ _) rfl
      _ ≤ ∑ e ∈ c.divisors, B e := sum_le_sum fun e he => by
          rw [hB]
          exact mul_le_mul_of_nonneg_left (sum_dualLattice_le hψ
            (Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 30) hc30)
            (Nat.dvd_of_mem_divisors he) u hv _ _) (Real.sqrt_nonneg _)
  -- The sum over the solutions.
  have h₁ : (((c ^ 3) ^ 3 * (#(congReps (c ^ 3) (a : ZMod (c ^ 3)) Y₁ Y₂) * (Y₁ * Y₂)) : ℕ) :
      ℝ) ≤ ((c ^ 3 : ℕ) : ℝ) * ∑ e ∈ c.divisors, B e := by
    calc (((c ^ 3) ^ 3 * (#(congReps (c ^ 3) (a : ZMod (c ^ 3)) Y₁ Y₂) * (Y₁ * Y₂)) : ℕ) : ℝ)
        ≤ (((c ^ 3) ^ 3 * ∑ t : (ZMod (c ^ 3))ˣ,
            diffCount (range (2 * Y₁)) (t ^ 3 * a⁻¹).val *
              diffCount (range (2 * Y₂)) (a * (t ^ 2)⁻¹).val : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left _ (card_congReps_mul_le c a Y₁ Y₂)
      _ ≤ ∑ t : (ZMod (c ^ 3))ˣ, ∑ h : ZMod (c ^ 3), ∑ k : ZMod (c ^ 3),
            expSumSq ψ (range (2 * Y₁)) h * expSumSq ψ (range (2 * Y₂)) k *
              ‖twistSum ψ (t ^ 3 * a⁻¹).val (a * (t ^ 2)⁻¹).val h k‖ :=
          sum_diffCount_mul_diffCount_le hψ _ _ (x := fun t => (t ^ 3 * a⁻¹).val)
            (y := fun t => (a * (t ^ 2)⁻¹).val) (fun t s => val_mul_oneAddMul_pow_three a t s)
            fun t s => val_mul_oneAddMul_pow_two a t s
      _ ≤ ∑ _t : (ZMod (c ^ 3))ˣ, ∑ e ∈ c.divisors, B e := sum_le_sum fun t _ => hfib t
      _ = (Fintype.card (ZMod (c ^ 3))ˣ : ℝ) * ∑ e ∈ c.divisors, B e := by
          rw [sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((c ^ 3 : ℕ) : ℝ) * ∑ e ∈ c.divisors, B e := by
          refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun e _ => hB0 e)
          rw [ZMod.card_units_eq_totient]
          exact_mod_cast Nat.totient_le _
  -- The bound in the form of `CompletionBound`.
  have hterm : ∀ e ∈ c.divisors, ((c ^ 3 : ℕ) : ℝ) * B e =
      4 * ((c : ℝ) * √(c : ℝ)) * ((2 * (Y₁ : ℝ) * e / (c : ℝ) ^ 3 + 1) *
        (2 * (Y₂ : ℝ) * e / (c : ℝ) ^ 2 + 1) / ((e : ℝ) * √(e : ℝ))) *
          ((c : ℝ) ^ 9 * ((Y₁ : ℝ) * Y₂)) := by
    intro e he
    have he0 : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_mem_divisors he
    obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ, 0 < s ∧ (c : ℝ) = s ^ 2 :=
      ⟨√(c : ℝ), Real.sqrt_pos.2 hc0, (Real.sq_sqrt hc0.le).symm⟩
    obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 0 < r ∧ (e : ℝ) = r ^ 2 :=
      ⟨√(e : ℝ), Real.sqrt_pos.2 he0, (Real.sq_sqrt he0.le).symm⟩
    have hsc : √(c : ℝ) = s := by rw [hs2, Real.sqrt_sq hs.le]
    have hre : √(e : ℝ) = r := by rw [hr2, Real.sqrt_sq hr.le]
    have hsq : √((c : ℝ) ^ 5 * e) = s ^ 5 * r := by
      rw [hs2, hr2, show (s ^ 2) ^ 5 * r ^ 2 = (s ^ 5 * r) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [hB, hsq, hsc, hre]
    push_cast
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors he) he0.ne', hs2, hr2]
    field_simp
    ring
  refine le_of_mul_le_mul_right ?_ (mul_pos (pow_pos hc0 9) hY)
  calc (#(congReps (c ^ 3) (a : ZMod (c ^ 3)) Y₁ Y₂) : ℝ) * ((c : ℝ) ^ 9 * ((Y₁ : ℝ) * Y₂))
      = (((c ^ 3) ^ 3 * (#(congReps (c ^ 3) (a : ZMod (c ^ 3)) Y₁ Y₂) * (Y₁ * Y₂)) : ℕ) :
          ℝ) := by
        push_cast
        ring
    _ ≤ ((c ^ 3 : ℕ) : ℝ) * ∑ e ∈ c.divisors, B e := h₁
    _ = ∑ e ∈ c.divisors, 4 * ((c : ℝ) * √(c : ℝ)) * ((2 * (Y₁ : ℝ) * e / (c : ℝ) ^ 3 + 1) *
          (2 * (Y₂ : ℝ) * e / (c : ℝ) ^ 2 + 1) / ((e : ℝ) * √(e : ℝ))) *
            ((c : ℝ) ^ 9 * ((Y₁ : ℝ) * Y₂)) := by
        rw [mul_sum]
        exact sum_congr rfl hterm
    _ = 4 * ((c : ℝ) * √(c : ℝ)) * (∑ e ∈ c.divisors, (2 * (Y₁ : ℝ) * e / (c : ℝ) ^ 3 + 1) *
          (2 * (Y₂ : ℝ) * e / (c : ℝ) ^ 2 + 1) / ((e : ℝ) * √(e : ℝ))) *
            ((c : ℝ) ^ 9 * ((Y₁ : ℝ) * Y₂)) := by
        rw [mul_sum, sum_mul]

/-! ## Assembly: the exponent $7/18$

Sum the bound of Step 3 over the surfaces $B_0 < c \le B$ with $B_0 = n^{1/6}$ and
$B = n^{2/9}$, and add the pairs outside the box from Step 1. -/

/-- A telescoping bound for $\sum_{k \le X} k^{-1/2}$. -/
lemma sum_Icc_inv_sqrt_le (X : ℕ) : ∑ k ∈ Icc 1 X, 1 / √(k : ℝ) ≤ 2 * √(X : ℝ) := by
  induction X with
  | zero =>
    rw [Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty]
    positivity
  | succ X ih =>
    obtain ⟨a, ha, ha2⟩ : ∃ a : ℝ, 0 ≤ a ∧ (X : ℝ) = a ^ 2 :=
      ⟨√(X : ℝ), Real.sqrt_nonneg _, (Real.sq_sqrt X.cast_nonneg).symm⟩
    obtain ⟨b, hb, hb2⟩ : ∃ b : ℝ, 0 < b ∧ (X : ℝ) + 1 = b ^ 2 :=
      ⟨√((X : ℝ) + 1), Real.sqrt_pos.2 (by positivity), (Real.sq_sqrt (by positivity)).symm⟩
    have key : 1 / b ≤ 2 * b - 2 * a := by
      rw [div_le_iff₀ hb]
      nlinarith [sq_nonneg (b - a)]
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    rw [hb2, Real.sqrt_sq hb.le]
    rw [ha2, Real.sqrt_sq ha] at ih
    linarith

/-- Grouping $c$ by $\gcd(c, n)$: every value of $c / \gcd(c, n)$ comes from at most $d(n)$
values of $c$. -/
lemma sum_div_gcd_le {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) {n : ℕ} (hn : n ≠ 0) (X : ℕ) :
    ∑ c ∈ Icc 1 X, f (c / c.gcd n) ≤ #n.divisors * ∑ k ∈ Icc 1 X, f k := by
  classical
  have hinj : Set.InjOn (fun c : ℕ => (c.gcd n, c / c.gcd n)) (Icc 1 X : Finset ℕ) := by
    intro c _ c' _ h
    simp only [Prod.mk.injEq] at h
    calc c = c.gcd n * (c / c.gcd n) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      _ = c'.gcd n * (c' / c'.gcd n) := by rw [h.2, h.1]
      _ = c' := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  calc ∑ c ∈ Icc 1 X, f (c / c.gcd n)
      = ∑ p ∈ (Icc 1 X).image fun c : ℕ => (c.gcd n, c / c.gcd n), f p.2 :=
        (sum_image (f := fun p : ℕ × ℕ => f p.2) hinj).symm
    _ ≤ ∑ p ∈ n.divisors ×ˢ Icc 1 X, f p.2 := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => hf _
        obtain ⟨c, hc, rfl⟩ := mem_image.1 hp
        obtain ⟨hc1, hcX⟩ := mem_Icc.1 hc
        exact mem_product.2 ⟨Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hn⟩, mem_Icc.2
          ⟨Nat.div_pos (Nat.gcd_le_left _ hc1) (Nat.gcd_pos_of_pos_left _ hc1),
            (Nat.div_le_self _ _).trans hcX⟩⟩
    _ = #n.divisors * ∑ k ∈ Icc 1 X, f k := by
        simp only [sum_product, sum_const, nsmul_eq_mul]

/-- If $F_c^2 \le (a u_c)^2 + b u_c$ for all $c \in s$ and $\sum_c u_c \le Z$, then
$\sum_c F_c \le a Z + (\# s \cdot b Z)^{1/2}$, by the Cauchy–Schwarz inequality. -/
lemma sum_le_of_sq_le {s : Finset ℕ} {F u : ℕ → ℝ} {a b Z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∀ c ∈ s, 0 ≤ u c) (h : ∀ c ∈ s, F c ^ 2 ≤ (a * u c) ^ 2 + b * u c)
    (hZ : ∑ c ∈ s, u c ≤ Z) : ∑ c ∈ s, F c ≤ a * Z + √(#s * (b * Z)) := by
  have hterm : ∀ c ∈ s, F c ≤ a * u c + √(b * u c) := by
    intro c hc
    have h₁ := mul_nonneg ha (hu c hc)
    have h₂ := mul_nonneg hb (hu c hc)
    have h₃ := Real.sqrt_nonneg (b * u c)
    refine (abs_le_of_sq_le_sq' ?_ (add_nonneg h₁ h₃)).2
    nlinarith [h c hc, Real.sq_sqrt h₂, mul_nonneg h₁ h₃]
  have hsum : ∑ c ∈ s, √(b * u c) ≤ √(#s * (b * Z)) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    calc (∑ c ∈ s, √(b * u c)) ^ 2 ≤ #s * ∑ c ∈ s, √(b * u c) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = #s * (b * ∑ c ∈ s, u c) := by
          congr 1
          rw [mul_sum]
          exact sum_congr rfl fun c hc => Real.sq_sqrt (mul_nonneg hb (hu c hc))
      _ ≤ #s * (b * Z) := by gcongr
  calc ∑ c ∈ s, F c ≤ ∑ c ∈ s, (a * u c + √(b * u c)) := sum_le_sum hterm
    _ = a * ∑ c ∈ s, u c + ∑ c ∈ s, √(b * u c) := by rw [sum_add_distrib, mul_sum]
    _ ≤ a * Z + √(#s * (b * Z)) := by gcongr

/-- **The sum over the surfaces.** Let $B \le X$. Count the primitive solutions in the cube
$[1, X]^4$ on the surface $y_2 = c$ with $y_1 \le c$, and sum over $B_0 < c \le B$. By
`card_filter_primFibreReps_sq_le` with $Y = c$, the surface contains
$\ll T^{3/2} (X / m^{1/2} + c / m^{1/4})$ of them, where $m = c / \gcd(c, 30 N)$. Every $m$
comes from at most $d(30 N)$ values of $c$. So the sum is
$\ll T^{3/2} d(30 N) (X B^{1/2} + B^{7/4})$. -/
theorem sum_card_filter_primFibreReps_le {K T : ℝ} (h : CompletionBound K) (hT0 : 0 ≤ T)
    {N X B : ℕ} (hT : ∀ n ∈ Icc 1 (X ^ 2), (#n.divisors : ℝ) ≤ T) (hN : N ≠ 0) (hBX : B ≤ X)
    (B₀ : ℕ) :
    ∑ c ∈ Ioc B₀ B, (#{q ∈ primFibreReps N X c | q.1.2 ≤ c} : ℝ) ≤
      √(5400 * K * T ^ 3) * X * (#(30 * N).divisors * (2 * √(B : ℝ))) +
        √(#(Ioc B₀ B) *
          (3 * K * T ^ 3 * (B : ℝ) ^ 2 * (#(30 * N).divisors * (2 * √(B : ℝ))))) := by
  have hK := h.nonneg
  have hu0 : ∀ c : ℕ, 0 ≤ 1 / √((c / c.gcd (30 * N) : ℕ) : ℝ) := fun c => by positivity
  have hZ : ∑ c ∈ Ioc B₀ B, 1 / √((c / c.gcd (30 * N) : ℕ) : ℝ) ≤
      #(30 * N).divisors * (2 * √(B : ℝ)) := by
    calc ∑ c ∈ Ioc B₀ B, 1 / √((c / c.gcd (30 * N) : ℕ) : ℝ)
        ≤ ∑ c ∈ Icc 1 B, 1 / √((c / c.gcd (30 * N) : ℕ) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (fun c hc => mem_Icc.2
            ⟨Nat.one_le_of_lt (mem_Ioc.1 hc).1, (mem_Ioc.1 hc).2⟩) fun c _ _ => hu0 c
      _ ≤ #(30 * N).divisors * ∑ k ∈ Icc 1 B, 1 / √(k : ℝ) :=
          sum_div_gcd_le (f := fun k => 1 / √(k : ℝ)) (fun k => by positivity)
            (mul_ne_zero (by norm_num) hN) B
      _ ≤ #(30 * N).divisors * (2 * √(B : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_le B) (Nat.cast_nonneg _)
  have hfib : ∀ c ∈ Ioc B₀ B, (#{q ∈ primFibreReps N X c | q.1.2 ≤ c} : ℝ) ^ 2 ≤
      (√(5400 * K * T ^ 3) * X * (1 / √((c / c.gcd (30 * N) : ℕ) : ℝ))) ^ 2 +
        3 * K * T ^ 3 * (B : ℝ) ^ 2 * (1 / √((c / c.gcd (30 * N) : ℕ) : ℝ)) := by
    intro c hc
    obtain ⟨hB₀c, hcB⟩ := mem_Ioc.1 hc
    have hc0 : 0 < c := Nat.zero_lt_of_lt hB₀c
    have hm0 : 0 < c / c.gcd (30 * N) :=
      Nat.div_pos (Nat.gcd_le_left _ hc0) (Nat.gcd_pos_of_pos_left _ hc0)
    have hsq := card_filter_primFibreReps_sq_le h hT0 hT (hcB.trans hBX) (le_refl c) (N := N)
    generalize c / c.gcd (30 * N) = m at hm0 hsq ⊢
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
    have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
    have hcB' : (c : ℝ) ≤ B := by exact_mod_cast hcB
    have h5400 : 0 ≤ 5400 * K * T ^ 3 := by positivity
    have e₁ : (√(5400 * K * T ^ 3) * X * (1 / √(m : ℝ))) ^ 2 =
        5400 * K * T ^ 3 * (X : ℝ) ^ 2 / m := by
      rw [mul_pow, mul_pow, Real.sq_sqrt h5400, div_pow, one_pow, Real.sq_sqrt hmR.le]
      ring
    have e₂ : 3 * K * T ^ 3 * (1800 * ((X : ℝ) ^ 2 * (c : ℝ) ^ 2) / ((c : ℝ) ^ 2 * m)) =
        5400 * K * T ^ 3 * (X : ℝ) ^ 2 / m := by
      field_simp
      ring
    calc (#{q ∈ primFibreReps N X c | q.1.2 ≤ c} : ℝ) ^ 2
        ≤ 3 * K * T ^ 3 * (1800 * ((X : ℝ) ^ 2 * (c : ℝ) ^ 2) / ((c : ℝ) ^ 2 * m) +
          (c : ℝ) ^ 2 / √(m : ℝ)) := hsq
      _ = 5400 * K * T ^ 3 * (X : ℝ) ^ 2 / m +
          3 * K * T ^ 3 * (c : ℝ) ^ 2 * (1 / √(m : ℝ)) := by
          rw [mul_add, e₂]
          ring
      _ ≤ (√(5400 * K * T ^ 3) * X * (1 / √(m : ℝ))) ^ 2 +
          3 * K * T ^ 3 * (B : ℝ) ^ 2 * (1 / √(m : ℝ)) := by
          rw [e₁]
          gcongr
  exact sum_le_of_sq_le (F := fun c => (#{q ∈ primFibreReps N X c | q.1.2 ≤ c} : ℝ))
    (u := fun c => 1 / √((c / c.gcd (30 * N) : ℕ) : ℝ)) (by positivity) (by positivity)
    (fun c _ => hu0 c) hfib hZ

/-- **The exponent $7/18$ for primitive pairs.** `CompletionBound K` gives
$\ll_\varepsilon m^{7/18 + \varepsilon}$ primitive pairs. Let $B_0 = m^{1/6}$ and
$B = m^{2/9}$. At most $2 B_0 B + 4 \sqrt{m / B} \le 8 m^{7/18}$ pairs lie outside the box
$B_0 < y_1, y_2 \le B$ (`card_activePairs_sdiff_Ioc_le`). A solution of a pair in the box has
$x_1, x_2 \le X = m^{1/4}$. So the pairs in the box are counted by
`card_primitiveActivePairs_inter_Ioc_le` and `sum_card_filter_primFibreReps_le`, which give
$\ll m^{\varepsilon} (X B^{1/2} + B^{7/4}) \ll m^{7/18 + \varepsilon}$. The terms $B_0 B$,
$\sqrt{m / B}$ and $B^{7/4}$ all equal $m^{7/18}$. -/
theorem card_primitiveActivePairs_le_of_completionBound {K : ℝ} (h : CompletionBound K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ m : ℕ, (#(primitiveActivePairs m) : ℝ) ≤ C * (m : ℝ) ^ ((7 : ℝ) / 18 + ε) := by
  have hK := h.nonneg
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * 3 = ε := ⟨ε / 3, by positivity, by ring⟩
  obtain ⟨C₁, hC₁⟩ := card_divisors_le_rpow hδ0
  have hC₁1 : 1 ≤ C₁ := by simpa using hC₁ 1
  have hC₁0 : 0 < C₁ := by linarith
  have h30 : (0 : ℝ) < 30 ^ δ := Real.rpow_pos_of_pos (by norm_num) δ
  obtain ⟨a₀, ha₀0, ha₀⟩ : ∃ a₀ : ℝ, 0 ≤ a₀ ∧ 5400 * K * C₁ ^ 3 ≤ a₀ ^ 2 := by
    have h₁ : 0 ≤ 5400 * K * C₁ ^ 3 := by positivity
    exact ⟨5400 * K * C₁ ^ 3 + 1, by linarith, by nlinarith⟩
  obtain ⟨b₀, hb₀0, hb₀⟩ : ∃ b₀ : ℝ, 0 ≤ b₀ ∧ 6 * K * C₁ ^ 4 * 30 ^ δ ≤ b₀ ^ 2 := by
    have h₁ : 0 ≤ 6 * K * C₁ ^ 4 * 30 ^ δ := by positivity
    exact ⟨6 * K * C₁ ^ 4 * 30 ^ δ + 1, by linarith, by nlinarith⟩
  have hconst : 0 ≤ 8 + 4 * a₀ * C₁ * 30 ^ δ + 2 * b₀ := by positivity
  refine ⟨8 + 4 * a₀ * C₁ * 30 ^ δ + 2 * b₀, fun n => ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · have h0 : primitiveActivePairs 0 = ∅ := by simp [primitiveActivePairs, activePairs, cubePairs]
    rw [h0, card_empty, Nat.cast_zero]
    exact mul_nonneg hconst (Real.rpow_nonneg le_rfl _)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨u, hu1, hu36⟩ : ∃ u : ℝ, 1 ≤ u ∧ u ^ 36 = n := by
    refine ⟨(n : ℝ) ^ ((1 : ℝ) / 36), Real.one_le_rpow hn1 (by norm_num), ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℝ, 1 ≤ L ∧ L = (n : ℝ) ^ δ :=
    ⟨_, Real.one_le_rpow hn1 hδ0.le, rfl⟩
  have hu0 : (0 : ℝ) < u := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  set B₀ := ⌊u ^ 6⌋₊
  set B := ⌊u ^ 8⌋₊
  set X := ⌊u ^ 9⌋₊
  have hB₀u : (B₀ : ℝ) ≤ u ^ 6 := Nat.floor_le (by positivity)
  have hBu : (B : ℝ) ≤ u ^ 8 := Nat.floor_le (by positivity)
  have hXu : (X : ℝ) ≤ u ^ 9 := Nat.floor_le (by positivity)
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast Nat.floor_pos.2 (one_le_pow₀ hu1)
  have huB : u ^ 8 < B + 1 := Nat.lt_floor_add_one _
  have hBX : B ≤ X := Nat.floor_le_floor (pow_le_pow_right₀ hu1 (by norm_num))
  -- The pairs outside the box `B₀ < y₁, y₂ ≤ B`.
  have hout : (#(primitiveActivePairs n \ Ioc B₀ B ×ˢ Ioc B₀ B) : ℝ) ≤ 8 * u ^ 14 := by
    have h₁ : (#(primitiveActivePairs n \ Ioc B₀ B ×ˢ Ioc B₀ B) : ℝ) ≤
        2 * ((B₀ : ℝ) * B) + 2 * #(largeReps n B) := by
      exact_mod_cast (card_le_card (sdiff_subset_sdiff (primitiveActivePairs_subset n)
        (subset_refl _))).trans (card_activePairs_sdiff_Ioc_le n B₀ B)
    have hsqrt : √((n : ℝ) / B) ≤ 3 / 2 * u ^ 14 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity), ← hu36]
      calc u ^ 36 = u ^ 28 * u ^ 8 := by ring
        _ ≤ u ^ 28 * (2 * B) := by gcongr; linarith
        _ ≤ (3 / 2 * u ^ 14) ^ 2 * B := by
            nlinarith [mul_nonneg (pow_nonneg hu0.le 28) (Nat.cast_nonneg (α := ℝ) B)]
    have h₂ := card_largeReps_le_two_mul_sqrt n (Nat.floor_pos.2 (one_le_pow₀ hu1) : 0 < B)
    have h₃ : (B₀ : ℝ) * B ≤ u ^ 14 := by
      calc (B₀ : ℝ) * B ≤ u ^ 6 * u ^ 8 := by gcongr
        _ = u ^ 14 := by ring
    linarith
  -- A solution of a pair in the box lies in the cube `[1, X]^4`.
  have hXle : ∀ x y : ℕ, B₀ < y → x ^ 2 * y ^ 3 ≤ n → x ≤ X := by
    intro x y hy hxy
    have huy : u ^ 6 ≤ y := (Nat.lt_of_floor_lt hy).le
    have hxy' : (x : ℝ) ^ 2 * (y : ℝ) ^ 3 ≤ n := by exact_mod_cast hxy
    have h₁ : (x : ℝ) ^ 2 * (u ^ 6) ^ 3 ≤ (u ^ 9) ^ 2 * (u ^ 6) ^ 3 := by
      calc (x : ℝ) ^ 2 * (u ^ 6) ^ 3 ≤ (x : ℝ) ^ 2 * (y : ℝ) ^ 3 := by gcongr
        _ ≤ (n : ℝ) := hxy'
        _ = (u ^ 9) ^ 2 * (u ^ 6) ^ 3 := by rw [← hu36]; ring
    have h₂ : (x : ℝ) ^ 2 ≤ (u ^ 9) ^ 2 := le_of_mul_le_mul_right h₁ (by positivity)
    exact Nat.le_floor ((pow_le_pow_iff_left₀ x.cast_nonneg (by positivity) two_ne_zero).1 h₂)
  have hin : (#(primitiveActivePairs n ∩ Ioc B₀ B ×ˢ Ioc B₀ B) : ℝ) ≤
      2 * ∑ c ∈ Ioc B₀ B, (#{q ∈ primFibreReps n X c | q.1.2 ≤ c} : ℝ) := by
    exact_mod_cast card_primitiveActivePairs_inter_Ioc_le hBX hXle
  -- The sum over the surfaces.
  have hT : ∀ w ∈ Icc 1 (X ^ 2), (#w.divisors : ℝ) ≤ C₁ * L := by
    intro w hw
    refine (hC₁ w).trans (mul_le_mul_of_nonneg_left ?_ hC₁0.le)
    rw [hL]
    refine Real.rpow_le_rpow w.cast_nonneg ?_ hδ0.le
    have h₁ : (w : ℝ) ≤ (X : ℝ) ^ 2 := by exact_mod_cast (mem_Icc.1 hw).2
    calc (w : ℝ) ≤ (X : ℝ) ^ 2 := h₁
      _ ≤ (u ^ 9) ^ 2 := by gcongr
      _ = u ^ 18 := by ring
      _ ≤ u ^ 36 := pow_le_pow_right₀ hu1 (by norm_num)
      _ = n := hu36
  have hD : (#(30 * n).divisors : ℝ) ≤ C₁ * (30 ^ δ * L) := by
    calc (#(30 * n).divisors : ℝ) ≤ C₁ * ((30 * n : ℕ) : ℝ) ^ δ := hC₁ _
      _ = C₁ * (30 ^ δ * L) := by
          push_cast
          rw [Real.mul_rpow (by norm_num) hn0.le, hL]
  have hsqrtB : √(B : ℝ) ≤ u ^ 4 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hBu.trans_eq (by ring)⟩
  have hcard : (#(Ioc B₀ B) : ℝ) ≤ u ^ 8 := by
    rw [Nat.card_Ioc]
    exact le_trans (by exact_mod_cast Nat.sub_le B B₀) hBu
  have hS := sum_card_filter_primFibreReps_le h (T := C₁ * L) (by positivity) hT hn.ne' hBX B₀
  have hterm₁ : √(5400 * K * (C₁ * L) ^ 3) * X * (#(30 * n).divisors * (2 * √(B : ℝ))) ≤
      2 * a₀ * C₁ * 30 ^ δ * L ^ 3 * u ^ 13 := by
    have hs : √(5400 * K * (C₁ * L) ^ 3) ≤ a₀ * L ^ 2 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc 5400 * K * (C₁ * L) ^ 3 = 5400 * K * C₁ ^ 3 * L ^ 3 := by ring
        _ ≤ a₀ ^ 2 * L ^ 4 :=
            mul_le_mul ha₀ (pow_le_pow_right₀ hL1 (by norm_num)) (by positivity) (by positivity)
        _ = (a₀ * L ^ 2) ^ 2 := by ring
    calc √(5400 * K * (C₁ * L) ^ 3) * X * (#(30 * n).divisors * (2 * √(B : ℝ)))
        ≤ a₀ * L ^ 2 * u ^ 9 * (C₁ * (30 ^ δ * L) * (2 * u ^ 4)) := by gcongr
      _ = 2 * a₀ * C₁ * 30 ^ δ * L ^ 3 * u ^ 13 := by ring
  have hterm₂ : √(#(Ioc B₀ B) * (3 * K * (C₁ * L) ^ 3 * (B : ℝ) ^ 2 *
      (#(30 * n).divisors * (2 * √(B : ℝ))))) ≤ b₀ * L ^ 2 * u ^ 14 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc (#(Ioc B₀ B) : ℝ) * (3 * K * (C₁ * L) ^ 3 * (B : ℝ) ^ 2 *
          (#(30 * n).divisors * (2 * √(B : ℝ))))
        ≤ u ^ 8 * (3 * K * (C₁ * L) ^ 3 * (u ^ 8) ^ 2 * (C₁ * (30 ^ δ * L) * (2 * u ^ 4))) := by
          gcongr
      _ = 6 * K * C₁ ^ 4 * 30 ^ δ * (L ^ 4 * u ^ 28) := by ring
      _ ≤ b₀ ^ 2 * (L ^ 4 * u ^ 28) := by gcongr
      _ = (b₀ * L ^ 2 * u ^ 14) ^ 2 := by ring
  have hpow : (n : ℝ) ^ ((7 : ℝ) / 18 + ε) = L ^ 3 * u ^ 14 := by
    have e₁ : L ^ 3 = (n : ℝ) ^ ε := by
      rw [hL, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      norm_num [hδ]
    have e₂ : u ^ 14 = (n : ℝ) ^ ((7 : ℝ) / 18) := by
      rw [← hu36, ← Real.rpow_natCast u 36, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast u 14]
      norm_num
    rw [e₁, e₂, ← Real.rpow_add hn0, add_comm]
  have hsplit : (#(primitiveActivePairs n) : ℝ) =
      #(primitiveActivePairs n ∩ Ioc B₀ B ×ˢ Ioc B₀ B) +
        #(primitiveActivePairs n \ Ioc B₀ B ×ˢ Ioc B₀ B) := by
    exact_mod_cast (card_inter_add_card_sdiff _ _).symm
  have hL2 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
  have hu13 : u ^ 13 ≤ u ^ 14 := pow_le_pow_right₀ hu1 (by norm_num)
  calc (#(primitiveActivePairs n) : ℝ)
      ≤ 2 * (2 * a₀ * C₁ * 30 ^ δ * L ^ 3 * u ^ 13 + b₀ * L ^ 2 * u ^ 14) + 8 * u ^ 14 := by
        linarith
    _ ≤ 2 * (2 * a₀ * C₁ * 30 ^ δ * L ^ 3 * u ^ 14 + b₀ * L ^ 3 * u ^ 14) +
        8 * (L ^ 3 * u ^ 14) := by
        have h8 : 8 * u ^ 14 ≤ 8 * (L ^ 3 * u ^ 14) := by
          nlinarith [mul_nonneg (sub_nonneg.2 hL3) (pow_nonneg hu0.le 14)]
        gcongr
    _ = (8 + 4 * a₀ * C₁ * 30 ^ δ + 2 * b₀) * (L ^ 3 * u ^ 14) := by ring
    _ = (8 + 4 * a₀ * C₁ * 30 ^ δ + 2 * b₀) * (n : ℝ) ^ ((7 : ℝ) / 18 + ε) := by rw [hpow]

/-- `CompletionBound K` gives $r(n) \ll_\varepsilon n^{7/18 + \varepsilon}$, by the
primitive divisor reduction (`card_activePairs_le_of_card_primitiveActivePairs_le`) and the
reduction to active pairs (`sumRep_le_of_card_activePairs_le`). -/
theorem sumRep_le_rpow_seven_eighteenths_of_completionBound {K : ℝ} (h : CompletionBound K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, (sumRep {n | Powerful n} n : ℝ) ≤ C * (n : ℝ) ^ ((7 : ℝ) / 18 + ε) + 2 := by
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ + δ + δ = ε := ⟨ε / 3, by positivity, by ring⟩
  obtain ⟨C₁, hC₁⟩ := card_primitiveActivePairs_le_of_completionBound h hδ0
  obtain ⟨C₂, hC₂⟩ := card_activePairs_le_of_card_primitiveActivePairs_le
    (θ := (7 : ℝ) / 18 + δ) (by positivity) hC₁ hδ0
  obtain ⟨C₃, hC₃⟩ := sumRep_le_of_card_activePairs_le
    (θ := (7 : ℝ) / 18 + δ + δ) (by positivity) hC₂ hδ0
  refine ⟨C₃, fun n => ?_⟩
  have h₁ := hC₃ n
  rwa [show (7 : ℝ) / 18 + δ + δ + δ = (7 : ℝ) / 18 + ε by rw [← hδ]; ring] at h₁

/-- **The exponent $7/18$.** For every $\varepsilon > 0$,
$r(n) \ll_\varepsilon n^{7/18 + \varepsilon}$. This follows from `completionBound_four` and
`sumRep_le_rpow_seven_eighteenths_of_completionBound`. It uses no hypothesis and no `sorry`. -/
theorem sumRep_le_rpow_seven_eighteenths {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, (sumRep {n | Powerful n} n : ℝ) ≤ C * (n : ℝ) ^ ((7 : ℝ) / 18 + ε) + 2 :=
  sumRep_le_rpow_seven_eighteenths_of_completionBound completionBound_four hε

/-- A bound $f(n) \le C n^{\theta} + 2$ for all $n$ gives a bound without the constant $2$:
there is $C' > 0$ with $f(n) \le C' n^{\theta}$ for all $n \ge 1$. -/
lemma exists_pos_forall_le_rpow {f : ℕ → ℝ} {θ C : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ n : ℕ, f n ≤ C * (n : ℝ) ^ θ + 2) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, 1 ≤ n → f n ≤ C' * (n : ℝ) ^ θ := by
  refine ⟨max C 0 + 2, by linarith [le_max_right C 0], fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (1 : ℝ) ≤ (n : ℝ) ^ θ := Real.one_le_rpow hn1 hθ
  have h₂ : C * (n : ℝ) ^ θ ≤ max C 0 * (n : ℝ) ^ θ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  linarith [h n]

/-- **The exponent $7/18$ in the standard form.** For every $\varepsilon > 0$ there is
$C > 0$ with $r(n) \le C n^{7/18 + \varepsilon}$ for all $n \ge 1$. The case $n = 0$ is
excluded because $0$ is powerful in `Nat.Powerful`, so $r(0) = 1$. -/
theorem sumRep_le_rpow_seven_eighteenths_of_one_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (sumRep {n | Powerful n} n : ℝ) ≤ C * (n : ℝ) ^ ((7 : ℝ) / 18 + ε) := by
  obtain ⟨C, hC⟩ := sumRep_le_rpow_seven_eighteenths hε
  exact exists_pos_forall_le_rpow (by positivity) hC

/-- **The exponent $7/18$ as a big-O bound.** For every $\varepsilon > 0$,
$r(n) = O(n^{7/18 + \varepsilon})$ as $n \to \infty$. -/
theorem sumRep_isBigO_rpow_seven_eighteenths {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ => (sumRep {n | Powerful n} n : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((7 : ℝ) / 18 + ε) := by
  obtain ⟨C, -, hC⟩ := sumRep_le_rpow_seven_eighteenths_of_one_le hε
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact hC n hn

end Erdos943
