/-
Copyright (c) 2026 Lua Viana Reis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lua Viana Reis
-/

module

public import Mathlib.InformationTheory.Coding.PrefixFree
public import MultilinearInterpolation.EQuasinorm.Basic
public import MultilinearInterpolation.EQuasinorm.ESeminorm
public import MultilinearInterpolation.EQuasinorm.Multisubadditive
import VersoBlueprint
meta import VersoBlueprint

/-!
In this file, we show that a c-{name}`EQuasinorm` is equivalent to an actual
{name}`ESeminorm` raised to a power $`p`, where $`p` is such that $`(2c)^p = 2`. This is
used to extend the results from seminorms to quasi-Banach spaces.

Following *Interpolation Spaces, An Introduction* by Jöran Bergh and Jörgen
 Löfström, lemma 3.10.1.

The core is a bound for functions $`g` with $`g(x+y) \le 2\max(g(x), g(y))`, proved by induction
along a binary prefix-free code; the code exists by the converse of Kraft's inequality.
-/

@[expose] public noncomputable section

open scoped NNReal ENNReal
open EQuasinorm

section TwoMax

variable {α ι : Type*} [AddCommMonoid α] {g : α → ℝ≥0∞}

-- Bergh–Löfström, Lemma 3.10.1, inequality (5).
/-- A sum indexed by the words of a binary prefix-free code is bounded by
$`\max_j 2^{|w_j|} g(a_j)`. -/
@[blueprint]
theorem map_sum_le_of_two_pow_length_mul_le (hg0 : g 0 = 0)
    (hg : ∀ x y, g (x + y) ≤ 2 * max (g x) (g y)) {s : Finset ι} {w : ι → List Bool}
    (hw : ∀ i ∈ s, ∀ j ∈ s, w i <+: w j → i = j) {a : ι → α} {B : ℝ≥0∞}
    (hB : ∀ j ∈ s, 2 ^ (w j).length * g (a j) ≤ B) :
    g (∑ j ∈ s, a j) ≤ B := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, ∀ j ∈ s, (w j).length ≤ N :=
    ⟨_, fun j hj ↦ s.le_sup (f := fun j ↦ (w j).length) hj⟩
  induction N using Nat.strong_induction_on generalizing s w B with | _ N ih
  rcases s.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp [hg0]
  rcases Finset.eq_singleton_or_nontrivial hj₀ with rfl | hs
  · grw [Finset.sum_singleton, ← hB j₀ hj₀]
    exact le_mul_of_one_le_left' (one_le_pow₀ one_le_two)
  -- With two words, none is `[]`, the prefix of every word.
  have hnil : ∀ j ∈ s, w j ≠ [] := fun j hj hj' ↦ by
    obtain ⟨i, hi, hij⟩ := hs.exists_ne j
    exact hij (hw j hj i hi (hj' ▸ List.nil_prefix)).symm
  -- The words starting with the letter `b` form, after removing it, a code of shorter words.
  have half (b : Bool) : g (∑ j ∈ s with (w j).head! = b, a j) ≤ B / 2 := by
    have := List.length_pos_of_ne_nil (hnil j₀ hj₀)
    have := hN j₀ hj₀
    refine ih (N - 1) (by omega) (w := fun j ↦ (w j).tail) ?_ ?_ ?_ <;>
      simp only [Finset.mem_filter, List.length_tail]
    · rintro i ⟨hi, rfl⟩ j ⟨hj, hji⟩ hij
      refine hw i hi j hj ?_
      rw [← List.cons_head!_tail (hnil i hi), ← List.cons_head!_tail (hnil j hj)]
      exact List.cons_prefix_cons.2 ⟨hji.symm, hij⟩
    · rintro j ⟨hj, -⟩
      rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_right_comm, ← pow_succ,
        Nat.sub_add_cancel (List.length_pos_of_ne_nil (hnil j hj))]
      exact hB j hj
    · exact fun j ⟨hj, _⟩ ↦ Nat.sub_le_sub_right (hN j hj) 1
  rw [← Finset.sum_fiberwise s (fun j ↦ (w j).head!) a, Fintype.sum_bool]
  grw [hg, half, half, max_self, ENNReal.mul_div_cancel' (by simp) (by simp)]

/-- The converse of Kraft's inequality, for binary codes over a finite index type. -/
@[blueprint]
theorem InformationTheory.exists_injective_isPrefixFree_of_sum_le_one [Fintype ι]
    (l : ι → ℕ) (h : ∑ i, (1 / 2 : ℝ) ^ l i ≤ 1) :
    ∃ w : ι → List Bool, Function.Injective w ∧ IsPrefixFree (Set.range w) ∧
      ∀ i, (w i).length = l i := by
  sorry

-- The choice of exponents in the proof of Bergh–Löfström, Lemma 3.10.1.
/-- Each $`b_i / \sum_j b_j` is rounded down to a power of two $`2^{-\nu_i}`. -/
theorem NNReal.exists_sum_le_one_two_pow_mul_le [Fintype ι] {b : ι → ℝ≥0}
    (hb : ∀ i, 0 < b i) :
    ∃ ν : ι → ℕ, ∑ i, (1 / 2 : ℝ) ^ ν i ≤ 1 ∧ ∀ i, 2 ^ ν i * b i ≤ 2 * ∑ j, b j := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ ↦ 0, by simp, fun i ↦ isEmptyElim i⟩
  set S := ∑ j, b j
  have hS : 0 < S := Finset.sum_pos (fun i _ ↦ hb i) Finset.univ_nonempty
  have hbS : ∀ i, b i ≤ S := fun i ↦ Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  choose n hn₁ hn₂ using fun i ↦ exists_nat_pow_near_of_lt_one (div_pos (hb i) hS)
    ((div_le_one hS).2 (hbS i)) (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) < 1)
  refine ⟨fun i ↦ n i + 1, ?_, fun i ↦ ?_⟩
  · have : ∑ i, (1 / 2 : ℝ≥0) ^ (n i + 1) ≤ 1 :=
      calc ∑ i, (1 / 2 : ℝ≥0) ^ (n i + 1) ≤ ∑ i, b i / S :=
            Finset.sum_le_sum fun i _ ↦ (hn₁ i).le
        _ = 1 := by rw [← Finset.sum_div, div_self hS.ne']
    simpa using NNReal.coe_le_coe.2 this
  · grw [(div_le_iff₀ hS).1 (hn₂ i)]
    rw [pow_succ', mul_assoc, ← mul_assoc (2 ^ n i), ← mul_pow]
    norm_num

/-- The finite-sum bound for strictly positive majorants $`b_i \ge g(a_i)`, which can be rounded
to powers of two. -/
theorem map_sum_le_two_mul_sum_of_le [Fintype ι] (hg0 : g 0 = 0)
    (hg : ∀ x y, g (x + y) ≤ 2 * max (g x) (g y)) {a : ι → α} {b : ι → ℝ≥0}
    (hb : ∀ i, 0 < b i) (hab : ∀ i, g (a i) ≤ b i) :
    g (∑ i, a i) ≤ 2 * ∑ i, (b i : ℝ≥0∞) := by
  obtain ⟨ν, hν, hνb⟩ := NNReal.exists_sum_le_one_two_pow_mul_le hb
  obtain ⟨w, hw, hwpf, hwl⟩ :=
    InformationTheory.exists_injective_isPrefixFree_of_sum_le_one ν hν
  refine map_sum_le_of_two_pow_length_mul_le hg0 hg
    (fun i _ j _ h ↦ hw (hwpf _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h)) fun j _ ↦ ?_
  grw [hwl, hab j]
  exact_mod_cast hνb j

-- Bergh–Löfström, Lemma 3.10.1, inequality (6).
/-- The two-term bound $`g(x+y) \le 2\max(g(x), g(y))` extends to finite sums, with the
maximum replaced by the sum. -/
@[blueprint]
theorem map_sum_le_two_mul_sum [Fintype ι] (hg0 : g 0 = 0)
    (hg : ∀ x y, g (x + y) ≤ 2 * max (g x) (g y)) (a : ι → α) :
    g (∑ i, a i) ≤ 2 * ∑ i, g (a i) := by
  rcases eq_or_ne (∑ i, g (a i)) ∞ with hM | hM
  · simp [hM]
  have hfin : ∀ i, g (a i) ≠ ∞ := fun i ↦ ENNReal.sum_ne_top.1 hM i (Finset.mem_univ i)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set δ : ℝ≥0 := ε / (2 * (Fintype.card ι + 1))
  have hδ : 0 < δ := by positivity
  have hδε : 2 * (Fintype.card ι * δ) ≤ ε := by
    rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
    ring_nf
    exact le_self_add
  calc g (∑ i, a i) ≤ 2 * ∑ i, (((g (a i)).toNNReal + δ : ℝ≥0) : ℝ≥0∞) :=
        map_sum_le_two_mul_sum_of_le hg0 hg (fun i ↦ add_pos_of_nonneg_of_pos zero_le hδ)
          fun i ↦ by simp [ENNReal.coe_toNNReal (hfin i)]
    _ = 2 * ∑ i, g (a i) + ((2 * (Fintype.card ι * δ) : ℝ≥0) : ℝ≥0∞) := by
        simp [Finset.sum_add_distrib, ENNReal.coe_toNNReal (hfin _), mul_add]
    _ ≤ 2 * ∑ i, g (a i) + ε := by gcongr

end TwoMax

namespace EQuasinorm

variable {α : Type*} [AddCommMonoid α] {A : EQuasinorm α} {p : ℝ}

/-- If $`(2C)^p = 2` then the exponent $`p` is positive. -/
lemma pos_of_rpow_two_mul_C_eq_two (hp : (2 * A.C) ^ p = 2) : 0 < p := by
  by_contra h
  rcases (not_lt.1 h).lt_or_eq with h | rfl
  · have : (2 * A.C) ^ p ≤ 1 :=
      ENNReal.rpow_le_one_of_one_le_of_neg (one_le_two.trans (le_mul_of_one_le_right' A.C_ge_one)) h
    rw [hp] at this
    norm_num at this
  · norm_num at hp

/-- The $`C`-triangle inequality raised to the power $`p`, where $`(2C)^p = 2`. -/
lemma enorm_add_rpow_le_two_mul_max (hp : (2 * A.C) ^ p = 2) (x y : α) :
    ‖x + y‖ₑ[A] ^ p ≤ 2 * max (‖x‖ₑ[A] ^ p) (‖y‖ₑ[A] ^ p) := by
  have hp0 := (pos_of_rpow_two_mul_C_eq_two hp).le
  calc ‖x + y‖ₑ[A] ^ p ≤ (A.C * (2 * max ‖x‖ₑ[A] ‖y‖ₑ[A])) ^ p := by
        grw [A.enorm_add_le_mul x y, two_mul]
        gcongr
        exacts [le_max_left _ _, le_max_right _ _]
    _ = 2 * max (‖x‖ₑ[A] ^ p) (‖y‖ₑ[A] ^ p) := by
        rw [mul_left_comm, ← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hp0, hp,
          (ENNReal.monotone_rpow_of_nonneg hp0).map_max]

-- Bergh–Löfström, Lemma 3.10.1, inequality (6).
/-- The Aoki–Rolewicz inequality for finite sums. -/
@[blueprint]
theorem enorm_sum_rpow_le_two_mul_sum (hp : (2 * A.C) ^ p = 2) {ι : Type*} (s : Finset ι)
    (a : ι → α) : ‖∑ j ∈ s, a j‖ₑ[A] ^ p ≤ 2 * ∑ j ∈ s, ‖a j‖ₑ[A] ^ p := by
  rw [← Finset.sum_coe_sort s, ← Finset.sum_coe_sort s]
  exact map_sum_le_two_mul_sum (g := fun x ↦ ‖x‖ₑ[A] ^ p)
    (by simp [ENNReal.zero_rpow_of_pos (pos_of_rpow_two_mul_C_eq_two hp)])
    (enorm_add_rpow_le_two_mul_max hp) _

variable (A p)

/-- The infimum of $`\sum_j \|a_j\|^p` over the finite decompositions $`a = \sum_j a_j`. The empty
decomposition is admitted; it is available only for $`a = 0`. -/
def starNorm (a : α) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (a' : Fin n → α) (_ : ∑ i, a' i = a), ∑ j, ‖a' j‖ₑ[A] ^ p

variable {A p}

lemma starNorm_le_of_sum_eq {a : α} {n : ℕ} {a' : Fin n → α} (h : ∑ i, a' i = a) :
    A.starNorm p a ≤ ∑ j, ‖a' j‖ₑ[A] ^ p :=
  iInf_le_of_le n (iInf_le_of_le a' (iInf_le _ h))

@[simp] lemma starNorm_zero : A.starNorm p 0 = 0 :=
  le_antisymm (by simpa using starNorm_le_of_sum_eq (A := A) (p := p) (a' := Fin.elim0) (by simp))
    zero_le

/-- Concatenating decompositions of $`x` and $`y` gives a decomposition of $`x + y`. -/
lemma starNorm_add_le (x y : α) : A.starNorm p (x + y) ≤ A.starNorm p x + A.starNorm p y := by
  refine ENNReal.le_iInf₂_add_iInf₂ fun n a' m b' ↦ ?_
  by_cases hx : ∑ i, a' i = x
  · by_cases hy : ∑ i, b' i = y
    · rw [iInf_pos hx, iInf_pos hy]
      refine (starNorm_le_of_sum_eq (a' := Fin.append a' b') ?_).trans_eq ?_ <;>
        simp [Fin.sum_univ_add, hx, hy]
    · simp [iInf_neg hy]
  · simp [iInf_neg hx]

lemma starNorm_le_enorm_rpow (a : α) : A.starNorm p a ≤ ‖a‖ₑ[A] ^ p := by
  simpa using starNorm_le_of_sum_eq (A := A) (p := p) (a' := fun _ : Fin 1 ↦ a) (by simp)

lemma enorm_rpow_le_two_mul_starNorm (hp : (2 * A.C) ^ p = 2) (a : α) :
    ‖a‖ₑ[A] ^ p ≤ 2 * A.starNorm p a := by
  simp only [starNorm, ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top]
  refine le_iInf₂ fun n a' ↦ le_iInf fun h ↦ ?_
  rw [← h]
  exact enorm_sum_rpow_le_two_mul_sum hp Finset.univ a'

variable (A p)

/-- The Aoki–Rolewicz seminorm {name}`starNorm`. -/
@[blueprint]
def aokiRolewicz (_hp : (2 * A.C) ^ p = 2) : ESeminorm α where
  enorm := ⟨A.starNorm p⟩
  enorm_zero := starNorm_zero
  enorm_add_le_mul x y := by simpa using starNorm_add_le x y
  C_eq_one := rfl

variable {A p}

-- Bergh–Löfström, Lemma 3.10.1, inequality (4).
/-- A $`C`-quasinorm raised to a power $`p` with $`(2C)^p = 2` is equivalent to the
Aoki–Rolewicz seminorm. -/
@[blueprint]
theorem aokiRolewicz_equiv_pow (hp : (2 * A.C) ^ p = 2) :
    (A.aokiRolewicz p hp).toEQuasinorm ≈ A.pow (pos_of_rpow_two_mul_C_eq_two hp) :=
  ⟨⟨2, by norm_num, enorm_rpow_le_two_mul_starNorm hp⟩,
    ⟨1, by norm_num, fun x ↦ by rw [one_mul]; exact starNorm_le_enorm_rpow x⟩⟩

end EQuasinorm
