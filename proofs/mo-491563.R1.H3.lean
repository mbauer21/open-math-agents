import OMAReductions.R_mo_491563_R1
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace OMA.Proof_mo_491563_H3

open Polynomial Finset BigOperators

/-- Coefficientwise nonnegativity of an integer polynomial. -/
private def NonnegPoly (p : Polynomial ℤ) : Prop :=
  ∀ k : ℕ, 0 ≤ p.coeff k

private lemma nonnegPoly_zero : NonnegPoly 0 := by
  intro k; simp

private lemma nonnegPoly_one : NonnegPoly 1 := by
  intro k; rw [coeff_one]; split_ifs <;> norm_num

private lemma nonnegPoly_X : NonnegPoly X := by
  intro k; rw [coeff_X]; split_ifs <;> norm_num

private lemma nonnegPoly_C {c : ℤ} (hc : 0 ≤ c) : NonnegPoly (C c) := by
  intro k; rw [coeff_C]; split_ifs <;> linarith

private lemma nonnegPoly_add {p q : Polynomial ℤ} (hp : NonnegPoly p) (hq : NonnegPoly q) :
    NonnegPoly (p + q) := by
  intro k; rw [coeff_add]; exact add_nonneg (hp k) (hq k)

private lemma nonnegPoly_mul {p q : Polynomial ℤ} (hp : NonnegPoly p) (hq : NonnegPoly q) :
    NonnegPoly (p * q) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

private lemma nonnegPoly_pow {p : Polynomial ℤ} (hp : NonnegPoly p) :
    ∀ n : ℕ, NonnegPoly (p ^ n)
  | 0 => by simpa using nonnegPoly_one
  | n + 1 => by rw [pow_succ]; exact nonnegPoly_mul (nonnegPoly_pow hp n) hp

private lemma nonnegPoly_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, NonnegPoly (f i)) : NonnegPoly (∑ i ∈ s, f i) := by
  intro k
  rw [finsetSum_coeff]
  exact Finset.sum_nonneg fun i hi => hf i hi k

private lemma nonnegPoly_C_mul {c : ℤ} {p : Polynomial ℤ} (hc : 0 ≤ c) (hp : NonnegPoly p) :
    NonnegPoly (C c * p) :=
  nonnegPoly_mul (nonnegPoly_C hc) hp

private lemma nonnegPoly_monomial {r : ℕ} {c : ℤ} (hc : 0 ≤ c) :
    NonnegPoly (monomial r c) := by
  intro k
  rw [coeff_monomial]
  split_ifs <;> linarith

private lemma coeff_comp_X_sq (p : Polynomial ℤ) (k : ℕ) :
    (p.comp (X ^ 2)).coeff k = if k % 2 = 0 then p.coeff (k / 2) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp, coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial n a =>
    rw [monomial_comp, ← pow_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases hk : k % 2 = 0
    · rw [if_pos hk]
      by_cases h : k = 2 * n
      · have h1 : n = k / 2 := by omega
        rw [if_pos h, if_pos h1]
      · have h1 : n ≠ k / 2 := by omega
        rw [if_neg h, if_neg h1]
    · rw [if_neg hk]
      have h : k ≠ 2 * n := by omega
      rw [if_neg h]

private lemma nonnegPoly_comp_X_sq {p : Polynomial ℤ} (hp : NonnegPoly p) :
    NonnegPoly (p.comp (X ^ 2)) := by
  intro k
  rw [coeff_comp_X_sq]
  split_ifs
  · exact hp (k / 2)
  · exact le_rfl

private lemma nonnegPoly_of_sub {p q : Polynomial ℤ} (h : NonnegPoly (p - q)) (hq : NonnegPoly q) :
    NonnegPoly p := by
  have hp : p = (p - q) + q := by ring
  rw [hp]
  exact nonnegPoly_add h hq

private lemma nonnegPoly_sub_mono {p q r : Polynomial ℤ} (h1 : NonnegPoly (p - q))
    (h2 : NonnegPoly (q - r)) : NonnegPoly (p - r) := by
  have : p - r = (p - q) + (q - r) := by ring
  rw [this]
  exact nonnegPoly_add h1 h2

/-! ### Part 1: Strong q-log-convexity of Type-B Narayana polynomials -/

private noncomputable def NB (m : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (m + 1), monomial r (((m.choose r : ℤ)) ^ 2)

private noncomputable def Wpoly (m k : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (m + 1), monomial r (((m.choose (r + k) * m.choose r : ℕ) : ℤ))

private lemma coeff_Wpoly (m k r : ℕ) :
    (Wpoly m k).coeff r = ((m.choose (r + k) * m.choose r : ℕ) : ℤ) := by
  unfold Wpoly
  rw [finsetSum_coeff]
  by_cases hr : r < m + 1
  · rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hbr; rw [coeff_monomial]; simp [hbr]
    · intro h; exact absurd (Finset.mem_range.mpr hr) h
  · have hrm : m < r := by omega
    rw [Finset.sum_eq_zero]
    · simp [Nat.choose_eq_zero_of_lt hrm]
    · intro b hb
      rw [coeff_monomial]
      have hbr : b ≠ r := by
        have := Finset.mem_range.mp hb
        omega
      simp [hbr]

private lemma Wpoly_zero (m : ℕ) : Wpoly m 0 = NB m := by
  unfold Wpoly NB
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [sq]

private lemma Wpoly_eq_zero_of_lt {m k : ℕ} (h : m < k) : Wpoly m k = 0 := by
  ext r
  rw [coeff_Wpoly, coeff_zero]
  have : m < r + k := by omega
  simp [Nat.choose_eq_zero_of_lt this]

private lemma nonnegPoly_NB (m : ℕ) : NonnegPoly (NB m) := by
  unfold NB
  exact nonnegPoly_sum _ _ fun r _ => nonnegPoly_monomial (sq_nonneg _)

private lemma Wpoly_succ_zero (m : ℕ) :
    Wpoly (m + 1) 0 = (1 + X) * Wpoly m 0 + X * (2 * Wpoly m 1) := by
  ext r
  rw [coeff_Wpoly, coeff_add, add_mul, one_mul, coeff_add]
  cases r with
  | zero =>
    simp [coeff_Wpoly]
  | succ r =>
    simp only [coeff_X_mul, coeff_Wpoly, coeff_ofNat_mul, Nat.add_zero]
    rw [Nat.choose_succ_succ]
    push_cast
    ring

private lemma Wpoly_succ_pos (m k : ℕ) (hk : 1 ≤ k) :
    Wpoly (m + 1) k = Wpoly m (k - 1) + (1 + X) * Wpoly m k + X * Wpoly m (k + 1) := by
  ext r
  rw [coeff_Wpoly, coeff_add, coeff_add, add_mul, one_mul, coeff_add]
  cases r with
  | zero =>
    have hk1 : k - 1 + 1 = k := by omega
    simp only [Nat.zero_add, coeff_Wpoly, coeff_X_mul_zero, add_zero, Nat.choose_zero_right,
      mul_one]
    conv_lhs => rw [← hk1, Nat.choose_succ_succ]
    rw [show (k - 1).succ = k by omega]
    push_cast
    ring
  | succ r =>
    have h1 : r + 1 + (k - 1) = r + k := by omega
    have h2 : r + 1 + k = (r + k) + 1 := by omega
    have h3 : r + (k + 1) = (r + k) + 1 := by omega
    simp only [coeff_Wpoly, coeff_X_mul, h1, h2, h3]
    rw [Nat.choose_succ_succ m (r + k), Nat.choose_succ_succ m r]
    push_cast
    ring

private noncomputable def Tmat (N : ℕ) : Matrix (Fin N) (Fin N) (Polynomial ℤ) :=
  Matrix.of fun i j =>
    if i.val = j.val then 1 + X
    else if j.val = i.val + 1 then X
    else if i.val = j.val + 1 then if j.val = 0 then 2 else 1
    else 0

private lemma Tmat_nonneg (N : ℕ) (i j : Fin N) : NonnegPoly (Tmat N i j) := by
  dsimp [Tmat]
  split_ifs
  · exact nonnegPoly_add nonnegPoly_one nonnegPoly_X
  · exact nonnegPoly_X
  · exact nonnegPoly_C (by norm_num)
  · exact nonnegPoly_one
  · exact nonnegPoly_zero

private def IsTP2 {N : ℕ} (A : Matrix (Fin N) (Fin N) (Polynomial ℤ)) : Prop :=
  ∀ i₁ i₂ j₁ j₂ : Fin N, i₁ < i₂ → j₁ < j₂ →
    NonnegPoly (A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁)

private lemma Tmat_TP2 (N : ℕ) : IsTP2 (Tmat N) := by
  intro i₁ i₂ j₁ j₂ hi hj
  have hi' : i₁.val < i₂.val := hi
  have hj' : j₁.val < j₂.val := hj
  by_cases h1 : i₁.val = j₁.val ∧ i₂.val = j₂.val ∧ i₂.val = i₁.val + 1
  · rcases h1 with ⟨rfl_ij, rfl_i2j2, hi2⟩
    have h11 : Tmat N i₁ j₁ = 1 + X := by dsimp [Tmat]; simp [rfl_ij]
    have h22 : Tmat N i₂ j₂ = 1 + X := by dsimp [Tmat]; simp [rfl_i2j2]
    have h12 : Tmat N i₁ j₂ = X := by
      dsimp [Tmat]
      have hne : i₁.val ≠ j₂.val := by omega
      have hsucc : j₂.val = i₁.val + 1 := by omega
      rw [if_neg hne, if_pos hsucc]
    have h21 : Tmat N i₂ j₁ = if j₁.val = 0 then 2 else 1 := by
      dsimp [Tmat]
      have hne1 : i₂.val ≠ j₁.val := by omega
      have hne2 : j₁.val ≠ i₂.val + 1 := by omega
      have hsucc : i₂.val = j₁.val + 1 := by omega
      rw [if_neg hne1, if_neg hne2, if_pos hsucc]
    rw [h11, h22, h12, h21]
    split_ifs
    · have : (1 + X) * (1 + X) - X * (2 : Polynomial ℤ) = 1 + X ^ 2 := by ring
      rw [this]
      exact nonnegPoly_add nonnegPoly_one (nonnegPoly_pow nonnegPoly_X 2)
    · have : (1 + X) * (1 + X) - X * (1 : Polynomial ℤ) = 1 + X + X ^ 2 := by ring
      rw [this]
      exact nonnegPoly_add (nonnegPoly_add nonnegPoly_one nonnegPoly_X)
        (nonnegPoly_pow nonnegPoly_X 2)
  · have hzero : Tmat N i₁ j₂ * Tmat N i₂ j₁ = 0 := by
      by_cases ha : Tmat N i₁ j₂ = 0
      · simp [ha]
      · have hb : Tmat N i₂ j₁ = 0 := by
          dsimp [Tmat] at ha ⊢
          have hcond_a : i₁.val = j₂.val ∨ j₂.val = i₁.val + 1 ∨ i₁.val = j₂.val + 1 := by
            by_contra hc; push Not at hc
            exact ha (by simp [hc.1, hc.2.1, hc.2.2])
          have hcond_b : i₂.val ≠ j₁.val ∧ j₁.val ≠ i₂.val + 1 ∧ i₂.val ≠ j₁.val + 1 := by
            omega
          simp [hcond_b.1, hcond_b.2.1, hcond_b.2.2]
        simp [hb]
    rw [hzero, sub_zero]
    exact nonnegPoly_mul (Tmat_nonneg N i₁ j₁) (Tmat_nonneg N i₂ j₂)

private lemma TP2_one (N : ℕ) : IsTP2 (1 : Matrix (Fin N) (Fin N) (Polynomial ℤ)) := by
  intro i₁ i₂ j₁ j₂ hi hj
  by_cases h1 : i₁ = j₁ ∧ i₂ = j₂
  · rcases h1 with ⟨rfl, rfl⟩
    have hne : i₁ ≠ i₂ := ne_of_lt hi
    simp [hne, hne.symm]
    exact nonnegPoly_one
  · have hprod0 : (1 : Matrix (Fin N) (Fin N) (Polynomial ℤ)) i₁ j₂ *
        (1 : Matrix (Fin N) (Fin N) (Polynomial ℤ)) i₂ j₁ = 0 := by
      by_cases h12 : i₁ = j₂
      · have h21 : i₂ ≠ j₁ := by
          intro h; subst h12; subst h; exact lt_asymm hi hj
        simp [Matrix.one_apply, h21]
      · simp [Matrix.one_apply, h12]
    rw [hprod0, sub_zero]
    by_cases ha : i₁ = j₁ <;> by_cases hb : i₂ = j₂ <;> simp [Matrix.one_apply, ha, hb]
    · exact nonnegPoly_one
    · exact nonnegPoly_zero
    · exact nonnegPoly_zero
    · exact nonnegPoly_zero

private lemma mat_nonneg_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) (Polynomial ℤ)}
    (hA : ∀ i j, NonnegPoly (A i j)) (hB : ∀ i j, NonnegPoly (B i j)) :
    ∀ i j, NonnegPoly ((A * B) i j) := by
  intro i j
  rw [Matrix.mul_apply]
  exact nonnegPoly_sum _ _ fun k _ => nonnegPoly_mul (hA i k) (hB k j)

private lemma TP2_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) (Polynomial ℤ)}
    (hA : IsTP2 A) (hB : IsTP2 B) : IsTP2 (A * B) := by
  intro i₁ i₂ j₁ j₂ hi hj
  -- 2x2 Cauchy-Binet identity
  have hcb : (A * B) i₁ j₁ * (A * B) i₂ j₂ - (A * B) i₁ j₂ * (A * B) i₂ j₁ =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N => p.1 < p.2),
        (A i₁ p.1 * A i₂ p.2 - A i₁ p.2 * A i₂ p.1) *
        (B p.1 j₁ * B p.2 j₂ - B p.1 j₂ * B p.2 j₁) := by
    simp only [Matrix.mul_apply]
    have hexpand :
        (∑ k₁ : Fin N, A i₁ k₁ * B k₁ j₁) * (∑ k₂ : Fin N, A i₂ k₂ * B k₂ j₂) -
        (∑ k₁ : Fin N, A i₁ k₁ * B k₁ j₂) * (∑ k₂ : Fin N, A i₂ k₂ * B k₂ j₁) =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)),
          A i₁ p.1 * A i₂ p.2 * (B p.1 j₁ * B p.2 j₂ - B p.1 j₂ * B p.2 j₁) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib,
        Finset.sum_product]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      ring
    rw [hexpand]
    let S_lt := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N => p.1 < p.2)
    let S_gt := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N => p.2 < p.1)
    let S_eq := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N => p.1 = p.2)
    have hpart : (Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)) = S_lt ∪ (S_gt ∪ S_eq) := by
      ext p; simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, true_iff]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    have hd1 : Disjoint S_lt (S_gt ∪ S_eq) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S_lt, S_gt, S_eq, Finset.mem_filter, Finset.mem_union, Finset.mem_product,
        Finset.mem_univ, true_and] at hp1 hp2
      rcases hp2 with hgt | heq
      · exact lt_asymm hp1 hgt
      · exact ne_of_lt hp1 heq
    have hd2 : Disjoint S_gt S_eq := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S_gt, S_eq, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hp1 hp2
      exact ne_of_lt hp1 hp2.symm
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hd1, Finset.sum_union hd2]
    have hSeq : ∑ p ∈ S_eq, A i₁ p.1 * A i₂ p.2 * (B p.1 j₁ * B p.2 j₂ - B p.1 j₂ * B p.2 j₁) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      simp only [S_eq, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      rw [hp]; ring
    rw [hSeq, add_zero]
    have hSgt : ∑ p ∈ S_gt, A i₁ p.1 * A i₂ p.2 * (B p.1 j₁ * B p.2 j₂ - B p.1 j₂ * B p.2 j₁) =
        ∑ p ∈ S_lt, -(A i₁ p.2 * A i₂ p.1 * (B p.1 j₁ * B p.2 j₂ - B p.1 j₂ * B p.2 j₁)) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        ext <;> simp_all
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hp ⊢
        exact hp
      · intro p _
        dsimp
        ring
    rw [hSgt, ← Finset.sum_add_distrib]
    change ∑ p ∈ S_lt, _ = ∑ p ∈ S_lt, _
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hcb]
  exact nonnegPoly_sum _ _ fun p hp => by
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    exact nonnegPoly_mul (hA i₁ i₂ p.1 p.2 hi hlt) (hB p.1 p.2 j₁ j₂ hlt hj)

private lemma Tmat_pow_nonneg (N m : ℕ) : ∀ i j : Fin N, NonnegPoly ((Tmat N ^ m) i j) := by
  induction m with
  | zero =>
    intro i j
    by_cases h : i = j <;> simp [h]
    · exact nonnegPoly_one
    · exact nonnegPoly_zero
  | succ m ih =>
    rw [pow_succ]
    exact mat_nonneg_mul ih (Tmat_nonneg N)

private lemma Tmat_pow_TP2 (N m : ℕ) : IsTP2 (Tmat N ^ m) := by
  induction m with
  | zero => simpa using TP2_one N
  | succ m ih =>
    rw [pow_succ]
    exact TP2_mul ih (Tmat_TP2 N)

private lemma Tmat_pow_col0 {N m : ℕ} (hm : m < N) :
    ∀ k : Fin N, (Tmat N ^ m) k ⟨0, by omega⟩ =
      if k.val = 0 then Wpoly m 0 else 2 * Wpoly m k.val := by
  induction m with
  | zero =>
    intro k
    by_cases hk : k.val = 0
    · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
      simp [hk0, Wpoly]
    · have hk0 : k ≠ ⟨0, by omega⟩ := fun h => hk (congrArg Fin.val h)
      have hpos : 0 < k.val := by omega
      simp [hk, hk0, Wpoly_eq_zero_of_lt hpos]
  | succ m ih =>
    intro k
    have hm' : m < N := by omega
    rw [pow_succ', Matrix.mul_apply]
    -- Only j with j.val in {k.val - 1, k.val, k.val + 1} contribute!
    have hsum : ∑ j : Fin N, Tmat N k j * (Tmat N ^ m) j ⟨0, by omega⟩ =
        (if hk0 : k.val = 0 then 0 else
          Tmat N k ⟨k.val - 1, by omega⟩ * (Tmat N ^ m) ⟨k.val - 1, by omega⟩ ⟨0, by omega⟩) +
        Tmat N k k * (Tmat N ^ m) k ⟨0, by omega⟩ +
        (if hk1 : k.val + 1 < N then
          Tmat N k ⟨k.val + 1, hk1⟩ * (Tmat N ^ m) ⟨k.val + 1, hk1⟩ ⟨0, by omega⟩ else 0) := by
      have hzero_out : ∀ j : Fin N,
          j.val ≠ k.val → j.val ≠ k.val + 1 → k.val ≠ j.val + 1 →
          Tmat N k j * (Tmat N ^ m) j ⟨0, by omega⟩ = 0 := by
        intro j h1 h2 h3
        have : Tmat N k j = 0 := by dsimp [Tmat]; simp [h1.symm, h2, h3]
        simp [this]
      by_cases hk0 : k.val = 0
      · by_cases hk1 : k.val + 1 < N
        · rw [dif_pos hk0, zero_add, dif_pos hk1]
          let kp : Fin N := ⟨k.val + 1, hk1⟩
          let s : Finset (Fin N) := {k, kp}
          have hsub : ∑ j : Fin N, Tmat N k j * (Tmat N ^ m) j ⟨0, by omega⟩ =
              ∑ j ∈ s, Tmat N k j * (Tmat N ^ m) j ⟨0, by omega⟩ := by
            symm
            apply Finset.sum_subset (Finset.subset_univ s)
            intro j _ hj
            apply hzero_out j
            · intro heq; have : j = k := Fin.ext heq; exact hj (by simp [s, this])
            · intro heq; have : j = kp := Fin.ext heq; exact hj (by simp [s, this])
            · omega
          rw [hsub, Finset.sum_pair]
          intro h; have := congrArg Fin.val h; dsimp [kp] at this; omega
        · omega
      · by_cases hk1 : k.val + 1 < N
        · rw [dif_neg hk0, dif_pos hk1]
          let km : Fin N := ⟨k.val - 1, by omega⟩
          let kp : Fin N := ⟨k.val + 1, hk1⟩
          let s : Finset (Fin N) := {km, k, kp}
          have hsub : ∑ j : Fin N, Tmat N k j * (Tmat N ^ m) j ⟨0, by omega⟩ =
              ∑ j ∈ s, Tmat N k j * (Tmat N ^ m) j ⟨0, by omega⟩ := by
            symm
            apply Finset.sum_subset (Finset.subset_univ s)
            intro j _ hj
            apply hzero_out j
            · intro heq; have : j = k := Fin.ext heq; exact hj (by simp [s, this])
            · intro heq; have : j = kp := Fin.ext heq; exact hj (by simp [s, this])
            · intro heq
              have : j = km := Fin.ext (by dsimp [km]; omega)
              exact hj (by simp [s, this])
          rw [hsub]
          have hne1 : km ≠ k := fun h => by have := congrArg Fin.val h; dsimp [km] at this; omega
          have hne2 : km ≠ kp := fun h => by have := congrArg Fin.val h; dsimp [km, kp] at this; omega
          have hne3 : k ≠ kp := fun h => by have := congrArg Fin.val h; dsimp [kp] at this; omega
          rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3]
          ring
        · rw [dif_neg hk0, dif_neg hk1, add_zero]
          let km : Fin N := ⟨k.val - 1, by omega⟩
          let s : Finset (Fin N) := {km, k}
          have hsub : ∑ j : Fin N, Tmat N k j * (Tmat N ^ m) j ⟨0, by omega⟩ =
              ∑ j ∈ s, Tmat N k j * (Tmat N ^ m) j ⟨0, by omega⟩ := by
            symm
            apply Finset.sum_subset (Finset.subset_univ s)
            intro j _ hj
            apply hzero_out j
            · intro heq; have : j = k := Fin.ext heq; exact hj (by simp [s, this])
            · omega
            · intro heq
              have : j = km := Fin.ext (by dsimp [km]; omega)
              exact hj (by simp [s, this])
          rw [hsub, Finset.sum_pair]
          intro h; have := congrArg Fin.val h; dsimp [km] at this; omega
    rw [hsum]
    by_cases hk0 : k.val = 0
    · have hk1 : k.val + 1 < N := by omega
      rw [dif_pos hk0, zero_add, dif_pos hk1, if_pos hk0]
      rw [ih hm' k, ih hm' ⟨k.val + 1, hk1⟩]
      have hkk : Tmat N k k = 1 + X := by dsimp [Tmat]; rw [if_pos rfl]
      have hkp : Tmat N k ⟨k.val + 1, hk1⟩ = X := by
        dsimp [Tmat]; rw [if_neg (by omega), if_pos rfl]
      rw [hkk, hkp]
      simp only [hk0, ↓reduceIte, Nat.zero_add, one_ne_zero]
      exact (Wpoly_succ_zero m).symm
    · rw [dif_neg hk0, if_neg hk0]
      have hkpos : 1 ≤ k.val := by omega
      rw [ih hm' ⟨k.val - 1, by omega⟩, ih hm' k]
      have hkk : Tmat N k k = 1 + X := by dsimp [Tmat]; rw [if_pos rfl]
      have hkm : Tmat N k ⟨k.val - 1, by omega⟩ = if k.val - 1 = 0 then 2 else 1 := by
        dsimp [Tmat]
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [hkk, hkm]
      have hprev : (if k.val - 1 = 0 then (2 : Polynomial ℤ) else 1) *
          (if k.val - 1 = 0 then Wpoly m 0 else 2 * Wpoly m (k.val - 1)) =
          2 * Wpoly m (k.val - 1) := by
        split_ifs with h
        · rw [h]
        · ring
      rw [hprev]
      have hnext : (if hk1 : k.val + 1 < N then
          Tmat N k ⟨k.val + 1, hk1⟩ * (Tmat N ^ m) ⟨k.val + 1, hk1⟩ ⟨0, by omega⟩ else 0) =
          X * (2 * Wpoly m (k.val + 1)) := by
        split_ifs with hk1
        · rw [ih hm' ⟨k.val + 1, hk1⟩]
          have hkp : Tmat N k ⟨k.val + 1, hk1⟩ = X := by
            dsimp [Tmat]; rw [if_neg (by omega), if_pos rfl]
          rw [hkp]
          simp
        · have hgt : m < k.val + 1 := by omega
          rw [Wpoly_eq_zero_of_lt hgt]; simp
      rw [hnext]
      simp only [hk0, ↓reduceIte]
      rw [Wpoly_succ_pos m k.val hkpos]
      ring

private lemma NB_eq_Tmat_pow {N m : ℕ} (hm : m < N) :
    NB m = (Tmat N ^ m) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  rw [Tmat_pow_col0 hm ⟨0, by omega⟩]
  simp [Wpoly_zero]

private lemma Tmat_mul_col0 {N : ℕ} (hN : 2 ≤ N) (A : Matrix (Fin N) (Fin N) (Polynomial ℤ))
    (i : Fin N) :
    (A * Tmat N) i ⟨0, by omega⟩ =
      A i ⟨0, by omega⟩ * (1 + X) + A i ⟨1, by omega⟩ * 2 := by
  rw [Matrix.mul_apply]
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hsub : ∑ j : Fin N, A i j * Tmat N j i0 =
      ∑ j ∈ ({i0, i1} : Finset (Fin N)), A i j * Tmat N j i0 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hj0 : j.val ≠ 0 := fun h => hj (by
      have : j = i0 := Fin.ext h
      simp [this])
    have hj1 : j.val ≠ 1 := fun h => hj (by
      have : j = i1 := Fin.ext h
      simp [this])
    have : Tmat N j i0 = 0 := by
      dsimp [Tmat, i0]
      rw [if_neg hj0, if_neg (by omega)]
    simp [this]
  rw [hsub, Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)]
  have h00 : Tmat N i0 i0 = 1 + X := by dsimp [Tmat, i0]
  have h10 : Tmat N i1 i0 = 2 := by dsimp [Tmat, i0, i1]
  rw [h00, h10]

private lemma NB_strong_qlogconvex (a c : ℕ) (hc : 1 ≤ c) :
    NonnegPoly (NB a * NB (a + c + 1) - NB (a + 1) * NB (a + c)) := by
  let N := a + c + 2
  have hN : 2 ≤ N := by omega
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have ha : NB a = (Tmat N ^ a) i0 i0 := NB_eq_Tmat_pow (N := N) (by omega)
  have ha1 : NB (a + 1) = (Tmat N ^ a) i0 i0 * (1 + X) + (Tmat N ^ a) i0 i1 * 2 := by
    rw [NB_eq_Tmat_pow (N := N) (by omega), pow_succ]
    exact Tmat_mul_col0 hN (Tmat N ^ a) i0
  have hac : NB (a + c) = ∑ k : Fin N, (Tmat N ^ c) i0 k * (Tmat N ^ a) k i0 := by
    have h1 : NB (a + c) = (Tmat N ^ (a + c)) i0 i0 := NB_eq_Tmat_pow (N := N) (by omega)
    rw [h1, show a + c = c + a by omega, pow_add, Matrix.mul_apply]
  have hac1 : NB (a + c + 1) =
      ∑ k : Fin N, (Tmat N ^ c) i0 k * ((Tmat N ^ a) k i0 * (1 + X) + (Tmat N ^ a) k i1 * 2) := by
    have h1 : NB (a + c + 1) = (Tmat N ^ (a + c + 1)) i0 i0 := NB_eq_Tmat_pow (N := N) (by omega)
    rw [h1, show a + c + 1 = c + (a + 1) by omega, pow_add, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ, Tmat_mul_col0 hN (Tmat N ^ a) k]
  have hid : NB a * NB (a + c + 1) - NB (a + 1) * NB (a + c) =
      ∑ k : Fin N, (2 : Polynomial ℤ) * (Tmat N ^ c) i0 k *
        ((Tmat N ^ a) i0 i0 * (Tmat N ^ a) k i1 - (Tmat N ^ a) i0 i1 * (Tmat N ^ a) k i0) := by
    rw [ha, ha1, hac, hac1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hid]
  exact nonnegPoly_sum _ _ fun k _ => by
    by_cases hk : k = i0
    · subst hk
      have : (Tmat N ^ a) i0 i0 * (Tmat N ^ a) i0 i1 -
          (Tmat N ^ a) i0 i1 * (Tmat N ^ a) i0 i0 = 0 := by ring
      rw [this, mul_zero]
      exact nonnegPoly_zero
    · have hklt : i0 < k := by
        change 0 < k.val
        have : k.val ≠ 0 := fun h => hk (Fin.ext h)
        omega
      have h01 : i0 < i1 := by change (0 : ℕ) < 1; omega
      exact nonnegPoly_mul
        (nonnegPoly_mul (nonnegPoly_C (by norm_num)) (Tmat_pow_nonneg N c i0 k))
        (Tmat_pow_TP2 N a i0 k i0 i1 hklt h01)

private lemma NB_nonneg (m : ℕ) : NonnegPoly (NB m) := by
  intro r
  rw [← Wpoly_zero, coeff_Wpoly]
  exact Nat.cast_nonneg _

private lemma NB_mono_step {m₁ m₂ : ℕ} (h : m₁ + 2 ≤ m₂) :
    NonnegPoly (NB m₁ * NB m₂ - NB (m₁ + 1) * NB (m₂ - 1)) := by
  have h1 := NB_strong_qlogconvex m₁ (m₂ - m₁ - 1) (by omega)
  have hm2 : m₁ + (m₂ - m₁ - 1) + 1 = m₂ := by omega
  have hm2' : m₁ + (m₂ - m₁ - 1) = m₂ - 1 := by omega
  rwa [hm2, hm2'] at h1

private lemma NB_step_bound (k : ℕ) (hk : 1 ≤ k) :
    NonnegPoly (2 * (1 + X) * NB (k - 1) - NB k) := by
  intro r
  rw [coeff_sub, show 2 * (1 + X) * NB (k - 1) = (2 : Polynomial ℤ) * ((1 + X) * NB (k - 1)) by ring,
    coeff_ofNat_mul, add_mul, one_mul, coeff_add]
  have hk1 : k - 1 + 1 = k := by omega
  rw [← Wpoly_zero, ← Wpoly_zero]
  cases r with
  | zero =>
    simp [coeff_Wpoly]
  | succ r =>
    simp only [coeff_X_mul, coeff_Wpoly, Nat.add_zero]
    have hch : k.choose (r + 1) = (k - 1).choose r + (k - 1).choose (r + 1) := by
      conv_lhs => rw [← hk1, Nat.choose_succ_succ]
    rw [hch]
    push_cast
    nlinarith [sq_nonneg (((k - 1).choose r : ℤ) - ((k - 1).choose (r + 1) : ℤ))]

/-! ### Part 2: Exact Bessel-Narayana decomposition of weightedTrinomial 1 n -/

private def A (n m : ℕ) : ℕ :=
  n.choose (2 * m) * (2 * m).choose m

private lemma A_eq_zero_of_lt {n m : ℕ} (h : n < 2 * m) : A n m = 0 := by
  simp [A, Nat.choose_eq_zero_of_lt h]

private lemma A_mul_factorials {n m : ℕ} (h : 2 * m ≤ n) :
    A n m * (n - 2 * m).factorial * m.factorial * m.factorial = n.factorial := by
  unfold A
  have h1 := Nat.choose_mul_factorial_mul_factorial h
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  have h2m : 2 * m - m = m := by omega
  rw [h2m] at h2
  calc
    n.choose (2 * m) * (2 * m).choose m * (n - 2 * m).factorial * m.factorial * m.factorial
      = n.choose (2 * m) * ((2 * m).choose m * m.factorial * m.factorial) * (n - 2 * m).factorial := by ring
    _ = n.choose (2 * m) * (2 * m).factorial * (n - 2 * m).factorial := by rw [h2]
    _ = n.factorial := h1

private lemma binom_trinom_identity {n k a b : ℕ} (hka : 2 * a ≤ k) (hnb : 2 * b ≤ n - k)
    (hkn : k ≤ n) :
    A n (a + b) * ((a + b).choose a) ^ 2 * (n - 2 * (a + b)).choose (k - 2 * a) =
      n.choose k * A k a * A (n - k) b := by
  have hab_le : 2 * (a + b) ≤ n := by omega
  have ha_le : a ≤ a + b := by omega
  have hka_le : k - 2 * a ≤ n - 2 * (a + b) := by omega
  have hden : 0 < a.factorial ^ 2 * b.factorial ^ 2 *
      (k - 2 * a).factorial * (n - k - 2 * b).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hden
  have hA_n := A_mul_factorials hab_le
  have hA_k := A_mul_factorials hka
  have hA_nk := A_mul_factorials hnb
  have hch_ab := Nat.choose_mul_factorial_mul_factorial ha_le
  have hab_sub : a + b - a = b := by omega
  rw [hab_sub] at hch_ab
  have hch_rem := Nat.choose_mul_factorial_mul_factorial hka_le
  have hrem_sub : n - 2 * (a + b) - (k - 2 * a) = n - k - 2 * b := by omega
  rw [hrem_sub] at hch_rem
  have hch_nk := Nat.choose_mul_factorial_mul_factorial hkn
  calc
    A n (a + b) * (a + b).choose a ^ 2 * (n - 2 * (a + b)).choose (k - 2 * a) *
        (a.factorial ^ 2 * b.factorial ^ 2 * (k - 2 * a).factorial * (n - k - 2 * b).factorial)
      = A n (a + b) * ((n - 2 * (a + b)).choose (k - 2 * a) * (k - 2 * a).factorial *
          (n - k - 2 * b).factorial) *
          ((a + b).choose a * a.factorial * b.factorial) *
          ((a + b).choose a * a.factorial * b.factorial) := by ring
    _ = A n (a + b) * (n - 2 * (a + b)).factorial * (a + b).factorial * (a + b).factorial := by
          rw [hch_rem, hch_ab]
    _ = n.factorial := hA_n
    _ = n.choose k * k.factorial * (n - k).factorial := hch_nk.symm
    _ = n.choose k * (A k a * (k - 2 * a).factorial * a.factorial * a.factorial) *
          (A (n - k) b * (n - k - 2 * b).factorial * b.factorial * b.factorial) := by
          rw [hA_k, hA_nk]
    _ = n.choose k * A k a * A (n - k) b *
        (a.factorial ^ 2 * b.factorial ^ 2 * (k - 2 * a).factorial * (n - k - 2 * b).factorial) := by
          ring

private lemma coeff_one_add_X_pow (d j : ℕ) :
    ((1 + X : Polynomial ℤ) ^ d).coeff j = (d.choose j : ℤ) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, finsetSum_coeff]
  by_cases hj : j < d + 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      rw [mul_comm, ← C_eq_natCast, coeff_C_mul_X_pow, if_neg hbj.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    intro b hb
    have hbj : j ≠ b := by have := Finset.mem_range.mp hb; omega
    rw [mul_comm, ← C_eq_natCast, coeff_C_mul_X_pow, if_neg hbj]

private lemma coeff_one_add_X_pow_mul_NB_comp (d m k : ℕ) :
    (((1 + X : Polynomial ℤ) ^ d) * (NB m).comp (X ^ 2)).coeff k =
      ∑ r ∈ Finset.range (m + 1),
        if 2 * r ≤ k then ((d.choose (k - 2 * r) * (m.choose r) ^ 2 : ℕ) : ℤ) else 0 := by
  rw [coeff_mul]
  have h1 : ∑ x ∈ Finset.antidiagonal k,
      ((1 + X : Polynomial ℤ) ^ d).coeff x.1 * ((NB m).comp (X ^ 2)).coeff x.2 =
      ∑ x ∈ (Finset.antidiagonal k).filter (fun x => x.2 % 2 = 0 ∧ x.2 / 2 < m + 1),
        ((1 + X : Polynomial ℤ) ^ d).coeff x.1 * ((NB m).comp (X ^ 2)).coeff x.2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x _ hx
    rw [coeff_comp_X_sq]
    by_cases hev : x.2 % 2 = 0
    · rw [if_pos hev]
      have hge : m < x.2 / 2 := by
        by_contra hle; push Not at hle
        exact hx (Finset.mem_filter.mpr ⟨‹_›, hev, by omega⟩)
      rw [← Wpoly_zero, coeff_Wpoly, Nat.choose_eq_zero_of_lt hge]
      simp
    · rw [if_neg hev, mul_zero]
  rw [h1]
  have h2 : ∑ r ∈ Finset.range (m + 1),
      (if 2 * r ≤ k then ((d.choose (k - 2 * r) * (m.choose r) ^ 2 : ℕ) : ℤ) else 0) =
      ∑ r ∈ (Finset.range (m + 1)).filter (fun r => 2 * r ≤ k),
        ((d.choose (k - 2 * r) * (m.choose r) ^ 2 : ℕ) : ℤ) := by
    rw [Finset.sum_filter]
  rw [h2]
  refine Finset.sum_bij (fun x _ => x.2 / 2) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_range] at hx ⊢
    omega
  · intro x₁ hx₁ x₂ hx₂ h
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx₁ hx₂
    ext <;> omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    refine ⟨(k - 2 * r, 2 * r), ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_antidiagonal]
    omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx
    rw [coeff_one_add_X_pow, coeff_comp_X_sq, if_pos hx.2.1, ← Wpoly_zero, coeff_Wpoly]
    have hx1 : x.1 = k - 2 * (x.2 / 2) := by omega
    rw [hx1]
    push_cast
    ring

private lemma weightedTrinomial_one_eq (n : ℕ) :
    OMA.S_mo_491563.weightedTrinomial 1 n =
      ∑ m ∈ Finset.range (n / 2 + 1),
        C (A n m : ℤ) * (1 + X) ^ (n - 2 * m) * (NB m).comp (X ^ 2) := by
  ext k
  unfold OMA.S_mo_491563.weightedTrinomial
  rw [finsetSum_coeff, finsetSum_coeff]
  have hlhs : (∑ j ∈ Finset.range (n + 1),
      (monomial j ((n.choose j : ℤ) ^ 1 * (OMA.S_mo_491563.centralTrinomial j : ℤ) *
        (OMA.S_mo_491563.centralTrinomial (n - j) : ℤ))).coeff k) =
      if k ≤ n then
        ((n.choose k * OMA.S_mo_491563.centralTrinomial k *
          OMA.S_mo_491563.centralTrinomial (n - k) : ℕ) : ℤ)
      else 0 := by
    by_cases hkn : k ≤ n
    · rw [if_pos hkn, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; rw [coeff_monomial, if_neg hjk]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [if_neg hkn, Finset.sum_eq_zero]
      intro j hj
      have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
      rw [coeff_monomial, if_neg hjk]
  rw [hlhs]
  have hrhs : ∑ m ∈ Finset.range (n / 2 + 1),
      (C (A n m : ℤ) * (1 + X) ^ (n - 2 * m) * (NB m).comp (X ^ 2)).coeff k =
      ∑ m ∈ Finset.range (n / 2 + 1), ∑ r ∈ Finset.range (m + 1),
        if 2 * r ≤ k then
          ((A n m * (m.choose r) ^ 2 * (n - 2 * m).choose (k - 2 * r) : ℕ) : ℤ)
        else 0 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_one_add_X_pow_mul_NB_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · push_cast; ring
    · simp
  rw [hrhs]
  by_cases hkn : k ≤ n
  · rw [if_pos hkn]
    unfold OMA.S_mo_491563.centralTrinomial
    have hL : ((n.choose k * (∑ a ∈ Finset.range (k / 2 + 1), k.choose (2 * a) * (2 * a).choose a) *
        (∑ b ∈ Finset.range ((n - k) / 2 + 1), (n - k).choose (2 * b) * (2 * b).choose b) : ℕ) : ℤ) =
        ∑ p ∈ (Finset.range (k / 2 + 1) ×ˢ Finset.range ((n - k) / 2 + 1)),
          ((n.choose k * A k p.1 * A (n - k) p.2 : ℕ) : ℤ) := by
      rw [Finset.sum_product]
      simp only [A, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hL]
    let S := (Finset.range (n / 2 + 1)).sigma (fun m => Finset.range (m + 1))
    have hR1 : (∑ m ∈ Finset.range (n / 2 + 1), ∑ r ∈ Finset.range (m + 1),
        if 2 * r ≤ k then
          ((A n m * (m.choose r) ^ 2 * (n - 2 * m).choose (k - 2 * r) : ℕ) : ℤ)
        else 0) =
        ∑ p ∈ S.filter (fun p => 2 * p.2 ≤ k ∧ 2 * (p.1 - p.2) ≤ n - k),
          ((A n p.1 * (p.1.choose p.2) ^ 2 * (n - 2 * p.1).choose (k - 2 * p.2) : ℕ) : ℤ) := by
      have hsig : (∑ m ∈ Finset.range (n / 2 + 1), ∑ r ∈ Finset.range (m + 1),
          if 2 * r ≤ k then
            ((A n m * (m.choose r) ^ 2 * (n - 2 * m).choose (k - 2 * r) : ℕ) : ℤ)
          else 0) =
          ∑ p ∈ S, if 2 * p.2 ≤ k then
            ((A n p.1 * (p.1.choose p.2) ^ 2 * (n - 2 * p.1).choose (k - 2 * p.2) : ℕ) : ℤ)
          else 0 := Finset.sum_sigma' _ _ _
      rw [hsig]
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [S, Finset.mem_sigma, Finset.mem_range] at hp
      by_cases h1 : 2 * p.2 ≤ k
      · rw [if_pos h1]
        by_cases h2 : 2 * (p.1 - p.2) ≤ n - k
        · rw [if_pos ⟨h1, h2⟩]
        · rw [if_neg (fun h => h2 h.2)]
          have hgt : n - 2 * p.1 < k - 2 * p.2 := by omega
          simp [Nat.choose_eq_zero_of_lt hgt]
      · rw [if_neg h1, if_neg (fun h => h1 h.1)]
    rw [hR1]
    refine Finset.sum_bij (fun p _ => (⟨p.1 + p.2, p.1⟩ : Sigma fun _ : ℕ => ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    · intro p₁ _ p₂ _ h
      have h1 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst h
      have h2 : p₁.1 = p₂.1 := (by simpa using h : p₁.1 + p₁.2 = p₂.1 + p₂.2 ∧ p₁.1 = p₂.1).2
      ext <;> omega
    · intro q hq
      rcases q with ⟨q1, q2⟩
      simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨(q2, q1 - q2), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]; omega
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
        omega
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      have hka : 2 * p.1 ≤ k := by omega
      have hnb : 2 * p.2 ≤ n - k := by omega
      exact_mod_cast (binom_trinom_identity hka hnb hkn).symm
  · rw [if_neg hkn]
    symm
    apply Finset.sum_eq_zero
    intro m hm
    apply Finset.sum_eq_zero
    intro r hr
    split_ifs with h2r
    · have hm' : m < n / 2 + 1 := Finset.mem_range.mp hm
      have hr' : r < m + 1 := Finset.mem_range.mp hr
      have hgt : n - 2 * m < k - 2 * r := by omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    · rfl

/-! ### Part 3: Positivity of S(n, s) for all n ≥ 8 and s ≤ n - 2 -/

private noncomputable def fpoly (n : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (n / 2 + 1), monomial m (A n m : ℤ)

private lemma coeff_fpoly (n m : ℕ) : (fpoly n).coeff m = (A n m : ℤ) := by
  unfold fpoly
  rw [finsetSum_coeff]
  by_cases hm : m < n / 2 + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; rw [coeff_monomial, if_neg hbm]
    · intro h; exact absurd (Finset.mem_range.mpr hm) h
  · rw [Finset.sum_eq_zero]
    · rw [A_eq_zero_of_lt (by omega), Nat.cast_zero]
    · intro b hb
      have hbm : b ≠ m := by have := Finset.mem_range.mp hb; omega
      rw [coeff_monomial, if_neg hbm]

private lemma A_succ_mul (n m : ℕ) :
    (n + 1) * A n m = (n + 1 - 2 * m) * A (n + 1) m := by
  by_cases h : 2 * m ≤ n
  · have hden : 0 < (n - 2 * m).factorial * m.factorial * m.factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hden
    have h1 := A_mul_factorials h
    have h2 := A_mul_factorials (show 2 * m ≤ n + 1 by omega)
    have hsub : n + 1 - 2 * m = (n - 2 * m) + 1 := by omega
    calc
      (n + 1) * A n m * ((n - 2 * m).factorial * m.factorial * m.factorial)
        = (n + 1) * (A n m * (n - 2 * m).factorial * m.factorial * m.factorial) := by ring
      _ = (n + 1) * n.factorial := by rw [h1]
      _ = (n + 1).factorial := (Nat.factorial_succ n).symm
      _ = A (n + 1) m * (n + 1 - 2 * m).factorial * m.factorial * m.factorial := h2.symm
      _ = A (n + 1) m * ((n + 1 - 2 * m) * (n - 2 * m).factorial) * m.factorial * m.factorial := by
            rw [hsub, Nat.factorial_succ]
      _ = (n + 1 - 2 * m) * A (n + 1) m * ((n - 2 * m).factorial * m.factorial * m.factorial) := by
            ring
  · have h0 : A n m = 0 := A_eq_zero_of_lt (by omega)
    by_cases h2 : 2 * m = n + 1
    · rw [h0, show n + 1 - 2 * m = 0 by omega]; simp
    · have h1 : A (n + 1) m = 0 := A_eq_zero_of_lt (by omega)
      simp [h0, h1]

private lemma A_deriv_nat {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    2 * m * A n m + n * A (n - 1) m = n * A n m := by
  have h := A_succ_mul (n - 1) m
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1] at h
  by_cases hm : 2 * m ≤ n
  · zify [hm] at h ⊢; linarith
  · have h0 : A n m = 0 := A_eq_zero_of_lt (by omega)
    have h1 : A (n - 1) m = 0 := A_eq_zero_of_lt (by omega)
    simp [h0, h1]

private lemma A_rec_nat (n m : ℕ) :
    (n + 2) * A (n + 2) m + (n + 1) * A n m =
      (2 * n + 3) * A (n + 1) m + if m = 0 then 0 else 4 * (n + 1) * A n (m - 1) := by
  by_cases hm0 : m = 0
  · subst hm0; simp [A]; ring
  · rw [if_neg hm0]
    by_cases h : 2 * m ≤ n + 2
    · have hden : 0 < (n + 2 - 2 * m).factorial * m.factorial * m.factorial := by positivity
      apply Nat.eq_of_mul_eq_mul_right hden
      have hA2 := A_mul_factorials h
      have hA1 : A (n + 1) m * (n + 2 - 2 * m).factorial * m.factorial * m.factorial =
          (n + 2 - 2 * m) * (n + 1).factorial := by
        by_cases h1 : 2 * m ≤ n + 1
        · have hsub : n + 2 - 2 * m = (n + 1 - 2 * m) + 1 := by omega
          rw [hsub, Nat.factorial_succ]
          calc
            A (n + 1) m * ((n + 1 - 2 * m + 1) * (n + 1 - 2 * m).factorial) * m.factorial * m.factorial
              = (n + 1 - 2 * m + 1) * (A (n + 1) m * (n + 1 - 2 * m).factorial * m.factorial * m.factorial) := by ring
            _ = (n + 1 - 2 * m + 1) * (n + 1).factorial := by rw [A_mul_factorials h1]
        · have : 2 * m = n + 2 := by omega
          rw [A_eq_zero_of_lt (by omega)]; simp [this]
      have hA0 : A n m * (n + 2 - 2 * m).factorial * m.factorial * m.factorial =
          (n + 2 - 2 * m) * (n + 1 - 2 * m) * n.factorial := by
        by_cases h0 : 2 * m ≤ n
        · have hsub1 : n + 2 - 2 * m = (n - 2 * m) + 2 := by omega
          have hsub2 : n + 1 - 2 * m = (n - 2 * m) + 1 := by omega
          rw [hsub1, hsub2, Nat.factorial_succ, Nat.factorial_succ]
          calc
            A n m * ((n - 2 * m + 2) * ((n - 2 * m + 1) * (n - 2 * m).factorial)) * m.factorial * m.factorial
              = (n - 2 * m + 2) * (n - 2 * m + 1) * (A n m * (n - 2 * m).factorial * m.factorial * m.factorial) := by ring
            _ = (n - 2 * m + 2) * (n - 2 * m + 1) * n.factorial := by rw [A_mul_factorials h0]
        · rw [A_eq_zero_of_lt (by omega)]
          have : n + 1 - 2 * m = 0 := by omega
          simp [this]
      have hAm1 : A n (m - 1) * (n + 2 - 2 * m).factorial * m.factorial * m.factorial =
          m * m * n.factorial := by
        have hm1 : 2 * (m - 1) ≤ n := by omega
        have hsub : n - 2 * (m - 1) = n + 2 - 2 * m := by omega
        have hm_eq : m = (m - 1) + 1 := by omega
        calc
          A n (m - 1) * (n + 2 - 2 * m).factorial * m.factorial * m.factorial
            = A n (m - 1) * (n - 2 * (m - 1)).factorial * (m * (m - 1).factorial) * (m * (m - 1).factorial) := by
                rw [hsub]; conv_lhs => rw [hm_eq, Nat.factorial_succ]; simp [← hm_eq]
          _ = m * m * (A n (m - 1) * (n - 2 * (m - 1)).factorial * (m - 1).factorial * (m - 1).factorial) := by ring
          _ = m * m * n.factorial := by rw [A_mul_factorials hm1]
      have hfac2 : (n + 2).factorial = (n + 2) * (n + 1) * n.factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; ring
      have hfac1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
      calc
        ((n + 2) * A (n + 2) m + (n + 1) * A n m) *
            ((n + 2 - 2 * m).factorial * m.factorial * m.factorial)
          = (n + 2) * (A (n + 2) m * (n + 2 - 2 * m).factorial * m.factorial * m.factorial) +
            (n + 1) * (A n m * (n + 2 - 2 * m).factorial * m.factorial * m.factorial) := by ring
        _ = (n + 2) * (n + 2).factorial + (n + 1) * ((n + 2 - 2 * m) * (n + 1 - 2 * m) * n.factorial) := by
              rw [hA2, hA0]
        _ = (2 * n + 3) * ((n + 2 - 2 * m) * (n + 1).factorial) +
            4 * (n + 1) * (m * m * n.factorial) := by
              rw [hfac2, hfac1]
              by_cases h0 : 2 * m ≤ n
              · zify [h, h0, show 2 * m ≤ n + 1 by omega]; ring
              · by_cases h1 : 2 * m = n + 1
                · have hsub1 : n + 2 - 2 * m = 1 := by omega
                  have hsub2 : n + 1 - 2 * m = 0 := by omega
                  rw [hsub1, hsub2]
                  have h4m : 4 * (m * m) = (n + 1) * (n + 1) := by
                    calc 4 * (m * m) = (2 * m) * (2 * m) := by ring
                      _ = (n + 1) * (n + 1) := by rw [h1]
                  calc
                    (n + 2) * ((n + 2) * (n + 1) * n.factorial) + (n + 1) * (1 * 0 * n.factorial)
                      = (2 * n + 3) * (1 * ((n + 1) * n.factorial)) + (n + 1) * ((n + 1) * (n + 1)) * n.factorial := by ring
                    _ = (2 * n + 3) * (1 * ((n + 1) * n.factorial)) + (n + 1) * (4 * (m * m)) * n.factorial := by rw [h4m]
                    _ = (2 * n + 3) * (1 * ((n + 1) * n.factorial)) + 4 * (n + 1) * (m * m * n.factorial) := by ring
                · have h2 : 2 * m = n + 2 := by omega
                  have hsub1 : n + 2 - 2 * m = 0 := by omega
                  have hsub2 : n + 1 - 2 * m = 0 := by omega
                  rw [hsub1, hsub2]
                  have h4m : 4 * (m * m) = (n + 2) * (n + 2) := by
                    calc 4 * (m * m) = (2 * m) * (2 * m) := by ring
                      _ = (n + 2) * (n + 2) := by rw [h2]
                  calc
                    (n + 2) * ((n + 2) * (n + 1) * n.factorial) + (n + 1) * (0 * 0 * n.factorial)
                      = (n + 1) * ((n + 2) * (n + 2)) * n.factorial := by ring
                    _ = (n + 1) * (4 * (m * m)) * n.factorial := by rw [h4m]
                    _ = (2 * n + 3) * (0 * ((n + 1) * n.factorial)) + 4 * (n + 1) * (m * m * n.factorial) := by ring
        _ = ((2 * n + 3) * A (n + 1) m + 4 * (n + 1) * A n (m - 1)) *
            ((n + 2 - 2 * m).factorial * m.factorial * m.factorial) := by
              rw [← hA1, ← hAm1]; ring
    · rw [A_eq_zero_of_lt (by omega), A_eq_zero_of_lt (by omega), A_eq_zero_of_lt (by omega),
        A_eq_zero_of_lt (by omega)]
      simp

private lemma fpoly_rec (n : ℕ) :
    C (n + 2 : ℤ) * fpoly (n + 2) =
      C (2 * n + 3 : ℤ) * fpoly (n + 1) + C (n + 1 : ℤ) * (4 * X - 1) * fpoly n := by
  ext m
  rw [coeff_C_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, sub_mul, one_mul, coeff_sub,
    show (4 : Polynomial ℤ) * X * fpoly n = (4 : Polynomial ℤ) * (X * fpoly n) by ring,
    coeff_ofNat_mul, coeff_fpoly, coeff_fpoly, coeff_fpoly]
  have hrec := A_rec_nat n m
  cases m with
  | zero =>
    simp only [↓reduceIte, add_zero] at hrec
    rw [coeff_X_mul_zero]
    zify at hrec ⊢
    linarith
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hrec
    rw [coeff_X_mul, coeff_fpoly]
    zify at hrec ⊢
    linarith

private lemma fpoly_step_nonneg (n : ℕ) : NonnegPoly (fpoly (n + 1) - fpoly n) := by
  intro m
  rw [coeff_sub, coeff_fpoly, coeff_fpoly]
  have hle : A n m ≤ A (n + 1) m := by
    unfold A
    exact Nat.mul_le_mul_right _ (Nat.choose_le_choose (2 * m) (Nat.le_succ n))
  omega

private lemma fpoly_nonneg (n : ℕ) : NonnegPoly (fpoly n) := by
  intro m; rw [coeff_fpoly]; exact Nat.cast_nonneg _

private noncomputable def Sval (n s : ℕ) : ℤ :=
  (fpoly n * fpoly (n + 2) - fpoly (n + 1) ^ 2).coeff s

private lemma coeff_fpoly_deriv_prod (a b s : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (2 * (s : ℤ)) * (fpoly a * fpoly b).coeff s =
      (a : ℤ) * ((fpoly a - fpoly (a - 1)) * fpoly b).coeff s +
      (b : ℤ) * (fpoly a * (fpoly b - fpoly (b - 1))).coeff s := by
  rw [coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hs : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
  rw [coeff_sub, coeff_sub, coeff_fpoly, coeff_fpoly, coeff_fpoly, coeff_fpoly]
  have hda : (2 * (x.1 : ℤ)) * A a x.1 = (a : ℤ) * (A a x.1 - A (a - 1) x.1) := by
    have := A_deriv_nat ha x.1; zify at this ⊢; linarith
  have hdb : (2 * (x.2 : ℤ)) * A b x.2 = (b : ℤ) * (A b x.2 - A (b - 1) x.2) := by
    have := A_deriv_nat hb x.2; zify at this ⊢; linarith
  have hsZ : (s : ℤ) = x.1 + x.2 := by omega
  rw [hsZ]
  calc
    2 * ((x.1 : ℤ) + x.2) * (A a x.1 * A b x.2)
      = (2 * (x.1 : ℤ) * A a x.1) * A b x.2 + A a x.1 * (2 * (x.2 : ℤ) * A b x.2) := by ring
    _ = (a : ℤ) * (A a x.1 - A (a - 1) x.1) * A b x.2 +
        A a x.1 * ((b : ℤ) * (A b x.2 - A (b - 1) x.2)) := by rw [hda, hdb]
    _ = (a : ℤ) * ((A a x.1 - A (a - 1) x.1) * A b x.2) +
        (b : ℤ) * (A a x.1 * (A b x.2 - A (b - 1) x.2)) := by ring

private lemma Sval_miracle {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    ((n + 2 : ℤ) * (2 * n + 2 - 2 * s)) * Sval n s =
      (n : ℤ) * (2 * n + 3) * Sval (n - 1) s +
      (fpoly n * (fpoly (n + 1) - fpoly n)).coeff s := by
  -- Step 1: (2n + 2 - 2s) * Sval n s = n * (f_{n-1} * f_{n+2} - f_n * f_{n+1}).coeff s
  have h1 : (2 * (n : ℤ) + 2 - 2 * s) * Sval n s =
      (n : ℤ) * (fpoly (n - 1) * fpoly (n + 2) - fpoly n * fpoly (n + 1)).coeff s := by
    have hd1 := coeff_fpoly_deriv_prod n (n + 2) s hn (by omega)
    have hd2 := coeff_fpoly_deriv_prod (n + 1) (n + 1) s (by omega) (by omega)
    simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega] at hd1 hd2
    have hS : Sval n s = (fpoly n * fpoly (n + 2)).coeff s - (fpoly (n + 1) * fpoly (n + 1)).coeff s := by
      unfold Sval; rw [sq, coeff_sub]
    rw [hS, mul_sub]
    have hdiff : (fpoly (n - 1) * fpoly (n + 2) - fpoly n * fpoly (n + 1)).coeff s =
        (fpoly (n - 1) * fpoly (n + 2)).coeff s - (fpoly n * fpoly (n + 1)).coeff s := coeff_sub _ _ _
    rw [hdiff]
    have hex1 : ((fpoly n - fpoly (n - 1)) * fpoly (n + 2)).coeff s =
        (fpoly n * fpoly (n + 2)).coeff s - (fpoly (n - 1) * fpoly (n + 2)).coeff s := by
      rw [sub_mul, coeff_sub]
    have hex2 : (fpoly n * (fpoly (n + 2) - fpoly (n + 1))).coeff s =
        (fpoly n * fpoly (n + 2)).coeff s - (fpoly n * fpoly (n + 1)).coeff s := by
      rw [mul_sub, coeff_sub]
    have hex3 : ((fpoly (n + 1) - fpoly n) * fpoly (n + 1)).coeff s =
        (fpoly (n + 1) * fpoly (n + 1)).coeff s - (fpoly n * fpoly (n + 1)).coeff s := by
      rw [sub_mul, coeff_sub]
    have hex4 : (fpoly (n + 1) * (fpoly (n + 1) - fpoly n)).coeff s =
        (fpoly (n + 1) * fpoly (n + 1)).coeff s - (fpoly n * fpoly (n + 1)).coeff s := by
      rw [mul_sub, coeff_sub, mul_comm (fpoly (n + 1)) (fpoly n)]
    rw [hex1, hex2] at hd1
    rw [hex3, hex4] at hd2
    push_cast at hd1 hd2
    linarith
  -- Step 2: n * (n + 2) * (f_{n-1} * f_{n+2} - f_n * f_{n+1}) =
  --   n * (2n + 3) * (f_{n-1} * f_{n+1} - f_n^2) + f_n * (f_{n+1} - f_n)
  have hpoly : C (n : ℤ) * C (n + 2 : ℤ) * (fpoly (n - 1) * fpoly (n + 2) - fpoly n * fpoly (n + 1)) =
      C (n : ℤ) * C (2 * n + 3 : ℤ) * (fpoly (n - 1) * fpoly (n + 1) - fpoly n ^ 2) +
      fpoly n * (fpoly (n + 1) - fpoly n) := by
    have hr1 := fpoly_rec n
    have hr0 := fpoly_rec (n - 1)
    have hn1 : n - 1 + 1 = n := by omega
    have hn2 : n - 1 + 2 = n + 1 := by omega
    rw [hn1, hn2] at hr0
    have hcast0 : C ((n - 1 : ℕ) + 2 : ℤ) = C (n + 1 : ℤ) := by congr 1; omega
    have hcast1 : C (2 * ((n - 1 : ℕ) : ℤ) + 3) = C (2 * n + 1 : ℤ) := by congr 1; omega
    have hcast2 : C (((n - 1 : ℕ) : ℤ) + 1) = C (n : ℤ) := by congr 1; omega
    rw [hcast0, hcast1, hcast2] at hr0
    have h4x : C (n : ℤ) * (4 * X - 1) * fpoly (n - 1) =
        C (n + 1 : ℤ) * fpoly (n + 1) - C (2 * n + 1 : ℤ) * fpoly n := by
      linear_combination -hr0
    have hC1 : C (n : ℤ) * C (2 * n + 3 : ℤ) - C (n + 1 : ℤ) * C (2 * n + 1 : ℤ) = -1 := by
      rw [← map_mul, ← map_mul, ← map_sub]
      calc C ((n : ℤ) * (2 * n + 3) - (n + 1) * (2 * n + 1)) = C (-1 : ℤ) := by congr 1; ring
        _ = -1 := by simp
    have hC2 : C (n + 1 : ℤ) * C (n + 1 : ℤ) - C (n : ℤ) * C (n + 2 : ℤ) = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub]
      calc C ((n + 1 : ℤ) * (n + 1) - n * (n + 2)) = C (1 : ℤ) := by congr 1; ring
        _ = 1 := by simp
    calc
      C (n : ℤ) * C (n + 2 : ℤ) * (fpoly (n - 1) * fpoly (n + 2) - fpoly n * fpoly (n + 1))
        = C (n : ℤ) * fpoly (n - 1) * (C (n + 2 : ℤ) * fpoly (n + 2)) -
          C (n : ℤ) * C (n + 2 : ℤ) * fpoly n * fpoly (n + 1) := by ring
      _ = C (n : ℤ) * fpoly (n - 1) *
            (C (2 * n + 3 : ℤ) * fpoly (n + 1) + C (n + 1 : ℤ) * (4 * X - 1) * fpoly n) -
          C (n : ℤ) * C (n + 2 : ℤ) * fpoly n * fpoly (n + 1) := by rw [hr1]
      _ = C (n : ℤ) * C (2 * n + 3 : ℤ) * (fpoly (n - 1) * fpoly (n + 1)) +
          C (n + 1 : ℤ) * fpoly n * (C (n : ℤ) * (4 * X - 1) * fpoly (n - 1)) -
          C (n : ℤ) * C (n + 2 : ℤ) * fpoly n * fpoly (n + 1) := by ring
      _ = C (n : ℤ) * C (2 * n + 3 : ℤ) * (fpoly (n - 1) * fpoly (n + 1)) +
          C (n + 1 : ℤ) * fpoly n * (C (n + 1 : ℤ) * fpoly (n + 1) - C (2 * n + 1 : ℤ) * fpoly n) -
          C (n : ℤ) * C (n + 2 : ℤ) * fpoly n * fpoly (n + 1) := by rw [h4x]
      _ = C (n : ℤ) * C (2 * n + 3 : ℤ) * (fpoly (n - 1) * fpoly (n + 1) - fpoly n ^ 2) +
          (C (n : ℤ) * C (2 * n + 3 : ℤ) - C (n + 1 : ℤ) * C (2 * n + 1 : ℤ)) * fpoly n ^ 2 +
          (C (n + 1 : ℤ) * C (n + 1 : ℤ) - C (n : ℤ) * C (n + 2 : ℤ)) * fpoly n * fpoly (n + 1) := by ring
      _ = C (n : ℤ) * C (2 * n + 3 : ℤ) * (fpoly (n - 1) * fpoly (n + 1) - fpoly n ^ 2) +
          fpoly n * (fpoly (n + 1) - fpoly n) := by rw [hC1, hC2]; ring
  have h2 := congrArg (fun p : Polynomial ℤ => p.coeff s) hpoly
  simp only [coeff_add, mul_assoc, coeff_C_mul] at h2
  have hSprev : Sval (n - 1) s = (fpoly (n - 1) * fpoly (n + 1) - fpoly n ^ 2).coeff s := by
    unfold Sval
    have hn1 : n - 1 + 1 = n := by omega
    have hn2 : n - 1 + 2 = n + 1 := by omega
    rw [hn1, hn2]
  rw [← hSprev] at h2
  calc
    ((n + 2 : ℤ) * (2 * n + 2 - 2 * s)) * Sval n s
      = (n + 2 : ℤ) * ((2 * n + 2 - 2 * s) * Sval n s) := by ring
    _ = (n + 2 : ℤ) * ((n : ℤ) * (fpoly (n - 1) * fpoly (n + 2) - fpoly n * fpoly (n + 1)).coeff s) := by
          rw [h1]
    _ = (n : ℤ) * ((n + 2 : ℤ) * (fpoly (n - 1) * fpoly (n + 2) - fpoly n * fpoly (n + 1)).coeff s) := by ring
    _ = (n : ℤ) * ((2 * n + 3 : ℤ) * Sval (n - 1) s) +
        (fpoly n * (fpoly (n + 1) - fpoly n)).coeff s := h2
    _ = (n : ℤ) * (2 * n + 3) * Sval (n - 1) s +
        (fpoly n * (fpoly (n + 1) - fpoly n)).coeff s := by ring

private lemma Sval_step {n s : ℕ} (hs : s ≤ n) (hprev : 0 ≤ Sval (n - 1) s) (hn : 1 ≤ n) :
    0 ≤ Sval n s := by
  have hm := Sval_miracle hn s
  have hpos1 : (0 : ℤ) < (n + 2 : ℤ) * (2 * n + 2 - 2 * s) := by
    have : (0 : ℤ) < 2 * n + 2 - 2 * s := by omega
    nlinarith
  have hpos2 : 0 ≤ (fpoly n * (fpoly (n + 1) - fpoly n)).coeff s :=
    nonnegPoly_mul (fpoly_nonneg n) (fpoly_step_nonneg n) s
  have hrhs : 0 ≤ (n : ℤ) * (2 * n + 3) * Sval (n - 1) s +
      (fpoly n * (fpoly (n + 1) - fpoly n)).coeff s := by
    have : 0 ≤ (n : ℤ) * (2 * n + 3) * Sval (n - 1) s := mul_nonneg (by positivity) hprev
    linarith
  nlinarith

/-! ### Part 3b: Base cases and full positivity of S(n, s) -/

private lemma A_shift_m {n m : ℕ} (h : 2 * m + 2 ≤ n) :
    (m + 1) ^ 2 * A n (m + 1) = (n - 2 * m) * (n - 2 * m - 1) * A n m := by
  have hden : 0 < (n - 2 * (m + 1)).factorial * m.factorial * m.factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hden
  have h1 := A_mul_factorials (show 2 * (m + 1) ≤ n by omega)
  have h2 := A_mul_factorials (show 2 * m ≤ n by omega)
  have hs1 : n - 2 * m = (n - 2 * m - 1) + 1 := by omega
  have hs2 : n - 2 * m - 1 = (n - 2 * (m + 1)) + 1 := by omega
  calc
    (m + 1) ^ 2 * A n (m + 1) * ((n - 2 * (m + 1)).factorial * m.factorial * m.factorial)
      = A n (m + 1) * (n - 2 * (m + 1)).factorial * ((m + 1) * m.factorial) * ((m + 1) * m.factorial) := by ring
    _ = A n (m + 1) * (n - 2 * (m + 1)).factorial * (m + 1).factorial * (m + 1).factorial := by
          rw [← Nat.factorial_succ]
    _ = n.factorial := h1
    _ = A n m * (n - 2 * m).factorial * m.factorial * m.factorial := h2.symm
    _ = A n m * ((n - 2 * m) * ((n - 2 * m - 1) * (n - 2 * (m + 1)).factorial)) *
          m.factorial * m.factorial := by
          conv_lhs => rw [hs1, Nat.factorial_succ, ← hs1, hs2, Nat.factorial_succ, ← hs2]
    _ = (n - 2 * m) * (n - 2 * m - 1) * A n m *
          ((n - 2 * (m + 1)).factorial * m.factorial * m.factorial) := by ring

private lemma A_succ_rat {n m : ℕ} (h : 2 * m ≤ n) :
    (A (n + 1) m : ℚ) = ((n + 1 : ℚ) / (n + 1 - 2 * m : ℚ)) * (A n m : ℚ) := by
  have hmul : ((n + 1 : ℚ) * (A n m : ℚ)) = ((n + 1 - 2 * m : ℚ)) * (A (n + 1) m : ℚ) := by
    have hm := A_succ_mul n m
    have hq : ((n + 1 : ℕ) : ℚ) * (A n m : ℚ) = ((n + 1 - 2 * m : ℕ) : ℚ) * (A (n + 1) m : ℚ) := by
      exact_mod_cast hm
    rw [Nat.cast_sub (by omega)] at hq
    push_cast at hq ⊢
    exact hq
  have hne : (n + 1 - 2 * m : ℚ) ≠ 0 := by
    have : (2 * m : ℚ) ≤ (n : ℚ) := by exact_mod_cast h
    linarith
  field_simp [hne]
  linarith

private lemma A_shift_down_rat {n m : ℕ} (h : 2 * m + 2 ≤ n) :
    (A n m : ℚ) = ((m + 1 : ℚ) ^ 2 / ((n - 2 * m : ℚ) * (n - 2 * m - 1 : ℚ))) * (A n (m + 1) : ℚ) := by
  have hmul : (m + 1 : ℚ) ^ 2 * (A n (m + 1) : ℚ) =
      (n - 2 * m : ℚ) * (n - 2 * m - 1 : ℚ) * (A n m : ℚ) := by
    have hm := A_shift_m h
    have hq : (((m + 1) ^ 2 : ℕ) : ℚ) * (A n (m + 1) : ℚ) =
        ((n - 2 * m : ℕ) : ℚ) * ((n - 2 * m - 1 : ℕ) : ℚ) * (A n m : ℚ) := by
      exact_mod_cast hm
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hq
    push_cast at hq ⊢
    exact hq
  have hne1 : (n - 2 * m : ℚ) ≠ 0 := by
    have : (2 * m + 2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast h
    linarith
  have hne2 : (n - 2 * m - 1 : ℚ) ≠ 0 := by
    have : (2 * m + 2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast h
    linarith
  have hden : (n - 2 * m : ℚ) * (n - 2 * m - 1 : ℚ) ≠ 0 := mul_ne_zero hne1 hne2
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  linarith

private lemma A_shift_up_rat {n m : ℕ} (h : 2 * m + 2 ≤ n) :
    (A n (m + 1) : ℚ) = ((n - 2 * m : ℚ) * (n - 2 * m - 1 : ℚ) / (m + 1 : ℚ) ^ 2) * (A n m : ℚ) := by
  have hmul : (m + 1 : ℚ) ^ 2 * (A n (m + 1) : ℚ) =
      (n - 2 * m : ℚ) * (n - 2 * m - 1 : ℚ) * (A n m : ℚ) := by
    have hm := A_shift_m h
    have hq : (((m + 1) ^ 2 : ℕ) : ℚ) * (A n (m + 1) : ℚ) =
        ((n - 2 * m : ℕ) : ℚ) * ((n - 2 * m - 1 : ℕ) : ℚ) * (A n m : ℚ) := by
      exact_mod_cast hm
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hq
    push_cast at hq ⊢
    exact hq
  have hne : (m + 1 : ℚ) ≠ 0 := by positivity
  field_simp [hne]
  linarith

private lemma Arat_0_m1 {k : ℕ} (hk : 1 ≤ k) :
    (A (2 * k) (k - 1) : ℚ) = ((k : ℚ) ^ 2 / 2) * (A (2 * k) k : ℚ) := by
  have h := A_shift_down_rat (n := 2 * k) (m := k - 1) (by omega)
  have hk1 : k - 1 + 1 = k := by omega
  rw [hk1] at h
  have hcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub hk]; simp
  rw [hcast] at h
  rw [h]; push_cast; ring

private lemma Arat_0_m2 {k : ℕ} (hk : 2 ≤ k) :
    (A (2 * k) (k - 2) : ℚ) = ((k : ℚ) ^ 2 * (k - 1) ^ 2 / 24) * (A (2 * k) k : ℚ) := by
  have h := A_shift_down_rat (n := 2 * k) (m := k - 2) (by omega)
  have hk1 : k - 2 + 1 = k - 1 := by omega
  rw [hk1, Arat_0_m1 (by omega)] at h
  have hcast : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by
    rw [Nat.cast_sub hk]; simp
  rw [hcast] at h
  rw [h]; push_cast; ring

private lemma Arat_1_0 (k : ℕ) :
    (A (2 * k + 1) k : ℚ) = (2 * k + 1 : ℚ) * (A (2 * k) k : ℚ) := by
  have h := A_succ_rat (n := 2 * k) (m := k) (by omega)
  rw [h]; push_cast; ring

private lemma Arat_1_m1 {k : ℕ} (hk : 1 ≤ k) :
    (A (2 * k + 1) (k - 1) : ℚ) = ((2 * k + 1 : ℚ) * k ^ 2 / 6) * (A (2 * k) k : ℚ) := by
  have h := A_succ_rat (n := 2 * k) (m := k - 1) (by omega)
  have hcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub hk]; simp
  rw [Arat_0_m1 hk, hcast] at h
  rw [h]; push_cast; ring

private lemma Arat_1_m2 {k : ℕ} (hk : 2 ≤ k) :
    (A (2 * k + 1) (k - 2) : ℚ) = ((2 * k + 1 : ℚ) * k ^ 2 * (k - 1) ^ 2 / 120) * (A (2 * k) k : ℚ) := by
  have h := A_succ_rat (n := 2 * k) (m := k - 2) (by omega)
  have hcast : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by rw [Nat.cast_sub hk]; simp
  rw [Arat_0_m2 hk, hcast] at h
  rw [h]; push_cast; ring

private lemma Arat_2_0 (k : ℕ) :
    (A (2 * k + 2) k : ℚ) = ((2 * k + 2 : ℚ) * (2 * k + 1) / 2) * (A (2 * k) k : ℚ) := by
  have h := A_succ_rat (n := 2 * k + 1) (m := k) (by omega)
  rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, Arat_1_0] at h
  rw [h]; push_cast; ring

private lemma Arat_2_p1 (k : ℕ) :
    (A (2 * k + 2) (k + 1) : ℚ) = (2 * (2 * k + 1 : ℚ) / (k + 1)) * (A (2 * k) k : ℚ) := by
  have h := A_shift_up_rat (n := 2 * k + 2) (m := k) (by omega)
  rw [Arat_2_0] at h
  have hne : (k + 1 : ℚ) ≠ 0 := by positivity
  rw [h]; push_cast; field_simp [hne]; ring

private lemma Arat_2_m1 {k : ℕ} (hk : 1 ≤ k) :
    (A (2 * k + 2) (k - 1) : ℚ) = ((2 * k + 2 : ℚ) * (2 * k + 1) * k ^ 2 / 24) * (A (2 * k) k : ℚ) := by
  have h := A_succ_rat (n := 2 * k + 1) (m := k - 1) (by omega)
  have hcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub hk]; simp
  rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, Arat_1_m1 hk, hcast] at h
  rw [h]; push_cast; ring

private lemma Arat_2_m2 {k : ℕ} (hk : 2 ≤ k) :
    (A (2 * k + 2) (k - 2) : ℚ) =
      ((2 * k + 2 : ℚ) * (2 * k + 1) * k ^ 2 * (k - 1) ^ 2 / 720) * (A (2 * k) k : ℚ) := by
  have h := A_succ_rat (n := 2 * k + 1) (m := k - 2) (by omega)
  have hcast : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by rw [Nat.cast_sub hk]; simp
  rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, Arat_1_m2 hk, hcast] at h
  rw [h]; push_cast; ring

private lemma Arat_3_p1 (k : ℕ) :
    (A (2 * k + 3) (k + 1) : ℚ) = (2 * (2 * k + 3 : ℚ) * (2 * k + 1) / (k + 1)) * (A (2 * k) k : ℚ) := by
  have h := A_succ_rat (n := 2 * k + 2) (m := k + 1) (by omega)
  rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega, Arat_2_p1] at h
  have hne : (k + 1 : ℚ) ≠ 0 := by positivity
  rw [h]; push_cast; field_simp [hne]; ring

private lemma Arat_3_0 (k : ℕ) :
    (A (2 * k + 3) k : ℚ) = ((2 * k + 3 : ℚ) * (2 * k + 2) * (2 * k + 1) / 6) * (A (2 * k) k : ℚ) := by
  have h := A_succ_rat (n := 2 * k + 2) (m := k) (by omega)
  rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega, Arat_2_0] at h
  rw [h]; push_cast; ring

private lemma Arat_3_m1 {k : ℕ} (hk : 1 ≤ k) :
    (A (2 * k + 3) (k - 1) : ℚ) =
      ((2 * k + 3 : ℚ) * (2 * k + 2) * (2 * k + 1) * k ^ 2 / 120) * (A (2 * k) k : ℚ) := by
  have h := A_succ_rat (n := 2 * k + 2) (m := k - 1) (by omega)
  have hcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub hk]; simp
  rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega, Arat_2_m1 hk, hcast] at h
  rw [h]; push_cast; ring

private lemma Arat_3_m2 {k : ℕ} (hk : 2 ≤ k) :
    (A (2 * k + 3) (k - 2) : ℚ) =
      ((2 * k + 3 : ℚ) * (2 * k + 2) * (2 * k + 1) * k ^ 2 * (k - 1) ^ 2 / 5040) * (A (2 * k) k : ℚ) := by
  have h := A_succ_rat (n := 2 * k + 2) (m := k - 2) (by omega)
  have hcast : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by rw [Nat.cast_sub hk]; simp
  rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega, Arat_2_m2 hk, hcast] at h
  rw [h]; push_cast; ring

private lemma Arat_4_p1 (k : ℕ) :
    (A (2 * k + 4) (k + 1) : ℚ) =
      ((2 * k + 4 : ℚ) * (2 * k + 3) * (2 * k + 1) / (k + 1)) * (A (2 * k) k : ℚ) := by
  have h := A_succ_rat (n := 2 * k + 3) (m := k + 1) (by omega)
  rw [show 2 * k + 3 + 1 = 2 * k + 4 by omega, Arat_3_p1] at h
  have hne : (k + 1 : ℚ) ≠ 0 := by positivity
  rw [h]; push_cast; field_simp [hne]; ring

private lemma Arat_4_p2 (k : ℕ) :
    (A (2 * k + 4) (k + 2) : ℚ) =
      (4 * (2 * k + 3 : ℚ) * (2 * k + 1) / ((k + 2) * (k + 1))) * (A (2 * k) k : ℚ) := by
  have h := A_shift_up_rat (n := 2 * k + 4) (m := k + 1) (by omega)
  rw [show k + 1 + 1 = k + 2 by omega, Arat_4_p1] at h
  have hne1 : (k + 1 : ℚ) ≠ 0 := by positivity
  have hne2 : (k + 2 : ℚ) ≠ 0 := by positivity
  rw [h]; push_cast; field_simp [hne1, hne2]; ring

private lemma Arat_4_0 (k : ℕ) :
    (A (2 * k + 4) k : ℚ) =
      ((2 * k + 4 : ℚ) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) / 24) * (A (2 * k) k : ℚ) := by
  have h := A_succ_rat (n := 2 * k + 3) (m := k) (by omega)
  rw [show 2 * k + 3 + 1 = 2 * k + 4 by omega, Arat_3_0] at h
  rw [h]; push_cast; ring

private lemma Arat_4_m1 {k : ℕ} (hk : 1 ≤ k) :
    (A (2 * k + 4) (k - 1) : ℚ) =
      ((2 * k + 4 : ℚ) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) * k ^ 2 / 720) * (A (2 * k) k : ℚ) := by
  have h := A_succ_rat (n := 2 * k + 3) (m := k - 1) (by omega)
  have hcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub hk]; simp
  rw [show 2 * k + 3 + 1 = 2 * k + 4 by omega, Arat_3_m1 hk, hcast] at h
  rw [h]; push_cast; ring

private lemma Arat_5_p2 (k : ℕ) :
    (A (2 * k + 5) (k + 2) : ℚ) =
      (4 * (2 * k + 5 : ℚ) * (2 * k + 3) * (2 * k + 1) / ((k + 2) * (k + 1))) * (A (2 * k) k : ℚ) := by
  have h := A_succ_rat (n := 2 * k + 4) (m := k + 2) (by omega)
  rw [show 2 * k + 4 + 1 = 2 * k + 5 by omega, Arat_4_p2] at h
  have hne1 : (k + 1 : ℚ) ≠ 0 := by positivity
  have hne2 : (k + 2 : ℚ) ≠ 0 := by positivity
  rw [h]; push_cast; field_simp [hne1, hne2]; ring

private lemma Arat_5_p1 (k : ℕ) :
    (A (2 * k + 5) (k + 1) : ℚ) =
      ((2 * k + 5 : ℚ) * (2 * k + 4) * (2 * k + 3) * (2 * k + 1) / (3 * (k + 1))) * (A (2 * k) k : ℚ) := by
  have h := A_succ_rat (n := 2 * k + 4) (m := k + 1) (by omega)
  rw [show 2 * k + 4 + 1 = 2 * k + 5 by omega, Arat_4_p1] at h
  have hne : (k + 1 : ℚ) ≠ 0 := by positivity
  rw [h]; push_cast; field_simp [hne]; ring

private lemma Arat_5_0 (k : ℕ) :
    (A (2 * k + 5) k : ℚ) =
      ((2 * k + 5 : ℚ) * (2 * k + 4) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) / 120) * (A (2 * k) k : ℚ) := by
  have h := A_succ_rat (n := 2 * k + 4) (m := k) (by omega)
  rw [show 2 * k + 4 + 1 = 2 * k + 5 by omega, Arat_4_0] at h
  rw [h]; push_cast; ring

private def cval (n s m₁ : ℕ) : ℤ :=
  (A n m₁ : ℤ) * (A (n + 2) (s - m₁) : ℤ) - (A (n + 1) m₁ : ℤ) * (A (n + 1) (s - m₁) : ℤ)

private lemma Sval_eq_sum (n s : ℕ) :
    Sval n s = ∑ m₁ ∈ Finset.range (s + 1), cval n s m₁ := by
  unfold Sval cval
  rw [sq, coeff_sub, coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
  · intro x hx
    have := Finset.mem_antidiagonal.mp hx
    exact Finset.mem_range.mpr (by omega)
  · intro x₁ hx₁ x₂ hx₂ h
    have h1 := Finset.mem_antidiagonal.mp hx₁
    have h2 := Finset.mem_antidiagonal.mp hx₂
    ext <;> omega
  · intro m₁ hm₁
    have := Finset.mem_range.mp hm₁
    refine ⟨(m₁, s - m₁), Finset.mem_antidiagonal.mpr (by omega), rfl⟩
  · intro x hx
    have h := Finset.mem_antidiagonal.mp hx
    have hx2 : x.2 = s - x.1 := by omega
    rw [hx2, coeff_fpoly, coeff_fpoly, coeff_fpoly, coeff_fpoly]

private lemma cval_eq_zero_of_outside {n s m₁ : ℕ}
    (h : n + 1 < 2 * m₁ ∨ n + 2 < 2 * (s - m₁)) : cval n s m₁ = 0 := by
  unfold cval
  rcases h with h1 | h2
  · rw [A_eq_zero_of_lt (n := n) (m := m₁) (by omega),
      A_eq_zero_of_lt (n := n + 1) (m := m₁) (by omega)]
    simp
  · rw [A_eq_zero_of_lt (n := n + 2) (m := s - m₁) (by omega),
      A_eq_zero_of_lt (n := n + 1) (m := s - m₁) (by omega)]
    simp

private lemma sum_range_eq_sum_Icc {α : Type*} [AddCommMonoid α] {s a b : ℕ} (f : ℕ → α)
    (hb : b ≤ s) (hzero : ∀ m, m ≤ s → (m < a ∨ b < m) → f m = 0) :
    ∑ m ∈ Finset.range (s + 1), f m = ∑ m ∈ Finset.Icc a b, f m := by
  symm
  apply Finset.sum_subset
  · intro m hm
    have := Finset.mem_Icc.mp hm
    exact Finset.mem_range.mpr (by omega)
  · intro m hm1 hm2
    have hms : m ≤ s := by have := Finset.mem_range.mp hm1; omega
    have hout : m < a ∨ b < m := by
      rw [Finset.mem_Icc] at hm2; omega
    exact hzero m hms hout

private def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => fastChoose n k * (n - k) / (k + 1)

private lemma fastChoose_eq (n : ℕ) : ∀ k : ℕ, fastChoose n k = n.choose k
  | 0 => by simp [fastChoose]
  | k + 1 => by
    unfold fastChoose
    rw [fastChoose_eq n k, ← Nat.choose_succ_right_eq n k, Nat.mul_div_cancel _ (Nat.succ_pos k)]

private def fastA (n m : ℕ) : ℕ :=
  fastChoose n (2 * m) * fastChoose (2 * m) m

private lemma fastA_eq (n m : ℕ) : fastA n m = A n m := by
  unfold fastA A
  rw [fastChoose_eq, fastChoose_eq]

private def sumUpTo (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | k + 1 => sumUpTo f k + f (k + 1)

private lemma sum_range_succ_eq_sumUpTo (f : ℕ → ℤ) :
    ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), f i = sumUpTo f k
  | 0 => by simp [sumUpTo]
  | k + 1 => by rw [Finset.sum_range_succ, sum_range_succ_eq_sumUpTo f k]; rfl

private lemma Sval_8_nonneg {s : ℕ} (hs : s ≤ 4) : 0 ≤ Sval 8 s := by
  rw [Sval_eq_sum, sum_range_succ_eq_sumUpTo]
  have heq : cval 8 s =
      (fun m₁ => (fastA 8 m₁ : ℤ) * (fastA 10 (s - m₁) : ℤ) -
        (fastA 9 m₁ : ℤ) * (fastA 9 (s - m₁) : ℤ)) := by
    funext m₁; unfold cval; rw [fastA_eq, fastA_eq, fastA_eq, fastA_eq]
  rw [heq]
  interval_cases s <;> decide

private lemma Sval_base_even {k : ℕ} (hk : 3 ≤ k) : 0 ≤ Sval (2 * k + 2) (2 * k) := by
  suffices hq : (0 : ℚ) ≤ (Sval (2 * k + 2) (2 * k) : ℚ) by exact_mod_cast hq
  rw [Sval_eq_sum]
  have hsum : ∑ m₁ ∈ Finset.range (2 * k + 1), cval (2 * k + 2) (2 * k) m₁ =
      ∑ m₁ ∈ Finset.Icc (k - 2) (k + 1), cval (2 * k + 2) (2 * k) m₁ := by
    apply sum_range_eq_sum_Icc _ (by omega)
    intro m hm hout
    apply cval_eq_zero_of_outside
    omega
  rw [hsum]
  have hIcc : Finset.Icc (k - 2) (k + 1) = {k - 2, k - 1, k, k + 1} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hIcc]
  have h1 : k - 2 ∉ ({k - 1, k, k + 1} : Finset ℕ) := by simp; omega
  have h2 : k - 1 ∉ ({k, k + 1} : Finset ℕ) := by simp; omega
  have h3 : k ∉ ({k + 1} : Finset ℕ) := by simp
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  unfold cval
  rw [show 2 * k + 2 + 2 = 2 * k + 4 by omega, show 2 * k + 2 + 1 = 2 * k + 3 by omega,
    show 2 * k - (k - 2) = k + 2 by omega, show 2 * k - (k - 1) = k + 1 by omega,
    show 2 * k - k = k by omega, show 2 * k - (k + 1) = k - 1 by omega]
  push_cast
  rw [Arat_2_m2 (by omega), Arat_4_p2, Arat_3_m2 (by omega), A_eq_zero_of_lt (n := 2 * k + 3) (m := k + 2) (by omega),
    Arat_2_m1 (by omega), Arat_4_p1, Arat_3_m1 (by omega), Arat_3_p1,
    Arat_2_0, Arat_4_0, Arat_3_0, Arat_2_p1, Arat_4_m1 (by omega)]
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  set B : ℚ := (A (2 * k) k : ℚ)
  set m : ℚ := (k : ℚ) - 3
  have hm : 0 ≤ m := by
    have : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  have hk_eq : (k : ℚ) = m + 3 := by ring
  have hne1 : (k + 1 : ℚ) ≠ 0 := by positivity
  have hne2 : (k + 2 : ℚ) ≠ 0 := by positivity
  have hid :
      ((2 * k + 2 : ℚ) * (2 * k + 1) * k ^ 2 * (k - 1) ^ 2 / 720 * B *
          (4 * (2 * k + 3) * (2 * k + 1) / ((k + 2) * (k + 1)) * B) +
        ((2 * k + 2) * (2 * k + 1) * k ^ 2 / 24 * B *
            ((2 * k + 4) * (2 * k + 3) * (2 * k + 1) / (k + 1) * B) -
          (2 * k + 3) * (2 * k + 2) * (2 * k + 1) * k ^ 2 / 120 * B *
            (2 * (2 * k + 3) * (2 * k + 1) / (k + 1) * B) +
        ((2 * k + 2) * (2 * k + 1) / 2 * B *
            ((2 * k + 4) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) / 24 * B) -
          (2 * k + 3) * (2 * k + 2) * (2 * k + 1) / 6 * B *
            ((2 * k + 3) * (2 * k + 2) * (2 * k + 1) / 6 * B) +
        (2 * (2 * k + 1) / (k + 1) * B *
            ((2 * k + 4) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) * k ^ 2 / 720 * B) -
          2 * (2 * k + 3) * (2 * k + 1) / (k + 1) * B *
            ((2 * k + 3) * (2 * k + 2) * (2 * k + 1) * k ^ 2 / 120 * B))))) =
      B ^ 2 / (45 * (k + 1 : ℚ) ^ 2 * (k + 2) ^ 2) *
        (16 * m ^ 8 + 448 * m ^ 7 + 5384 * m ^ 6 + 36112 * m ^ 5 + 146849 * m ^ 4 +
          366592 * m ^ 3 + 537511 * m ^ 2 + 405048 * m + 105840) := by
    field_simp [hne1, hne2]
    rw [hk_eq]
    ring
  rw [hid]
  positivity

private lemma Sval_base_odd {k : ℕ} (hk : 2 ≤ k) : 0 ≤ Sval (2 * k + 3) (2 * k + 1) := by
  suffices hq : (0 : ℚ) ≤ (Sval (2 * k + 3) (2 * k + 1) : ℚ) by exact_mod_cast hq
  rw [Sval_eq_sum]
  have hsum : ∑ m₁ ∈ Finset.range (2 * k + 2), cval (2 * k + 3) (2 * k + 1) m₁ =
      ∑ m₁ ∈ Finset.Icc (k - 1) (k + 2), cval (2 * k + 3) (2 * k + 1) m₁ := by
    apply sum_range_eq_sum_Icc _ (by omega)
    intro m hm hout
    rcases hout with hlt | hgt
    · exact cval_eq_zero_of_outside (Or.inr (by omega))
    · exact cval_eq_zero_of_outside (Or.inl (by omega))
  rw [hsum]
  have hIcc : Finset.Icc (k - 1) (k + 2) = {k - 1, k, k + 1, k + 2} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hIcc]
  have h1 : k - 1 ∉ ({k, k + 1, k + 2} : Finset ℕ) := by simp; omega
  have h2 : k ∉ ({k + 1, k + 2} : Finset ℕ) := by simp
  have h3 : k + 1 ∉ ({k + 2} : Finset ℕ) := by simp
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  unfold cval
  rw [show 2 * k + 3 + 2 = 2 * k + 5 by omega, show 2 * k + 3 + 1 = 2 * k + 4 by omega,
    show 2 * k + 1 - (k - 1) = k + 2 by omega, show 2 * k + 1 - k = k + 1 by omega,
    show 2 * k + 1 - (k + 1) = k by omega, show 2 * k + 1 - (k + 2) = k - 1 by omega]
  push_cast
  rw [Arat_3_m1 (by omega), Arat_5_p2, Arat_4_m1 (by omega), Arat_4_p2,
    Arat_3_0, Arat_5_p1, Arat_4_0, Arat_4_p1,
    Arat_3_p1, Arat_5_0, A_eq_zero_of_lt (n := 2 * k + 3) (m := k + 2) (by omega)]
  simp only [Nat.cast_zero, zero_mul, zero_sub]
  set B : ℚ := (A (2 * k) k : ℚ)
  have hne1 : (k + 1 : ℚ) ≠ 0 := by positivity
  have hne2 : (k + 2 : ℚ) ≠ 0 := by positivity
  have hid :
      ((2 * k + 3 : ℚ) * (2 * k + 2) * (2 * k + 1) * k ^ 2 / 120 * B *
          (4 * (2 * k + 5) * (2 * k + 3) * (2 * k + 1) / ((k + 2) * (k + 1)) * B) -
        (2 * k + 4) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) * k ^ 2 / 720 * B *
          (4 * (2 * k + 3) * (2 * k + 1) / ((k + 2) * (k + 1)) * B) +
      ((2 * k + 3) * (2 * k + 2) * (2 * k + 1) / 6 * B *
          ((2 * k + 5) * (2 * k + 4) * (2 * k + 3) * (2 * k + 1) / (3 * (k + 1)) * B) -
        (2 * k + 4) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) / 24 * B *
          ((2 * k + 4) * (2 * k + 3) * (2 * k + 1) / (k + 1) * B) +
      ((2 * (2 * k + 3) * (2 * k + 1) / (k + 1) * B *
          ((2 * k + 5) * (2 * k + 4) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) / 120 * B) -
        (2 * k + 4) * (2 * k + 3) * (2 * k + 1) / (k + 1) * B *
          ((2 * k + 4) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) / 24 * B)) +
      -(4 * (2 * k + 3) * (2 * k + 1) / ((k + 2) * (k + 1)) * B *
          ((2 * k + 4) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) * k ^ 2 / 720 * B))))) =
      B ^ 2 / (45 * (k + 1 : ℚ) ^ 2 * (k + 2) ^ 2) *
        (64 * (k : ℚ) ^ 8 + 832 * k ^ 7 + 4256 * k ^ 6 + 11488 * k ^ 5 +
          18116 * k ^ 4 + 17188 * k ^ 3 + 9604 * k ^ 2 + 2892 * k + 360) := by
    field_simp [hne1, hne2]
    ring
  rw [hid]
  positivity

private lemma Sval_mono_n {n₀ s : ℕ} (h0 : s ≤ n₀) (hn0 : 1 ≤ n₀) (hbase : 0 ≤ Sval n₀ s) :
    ∀ d : ℕ, 0 ≤ Sval (n₀ + d) s
  | 0 => by simpa using hbase
  | d + 1 => by
    have ih := Sval_mono_n h0 hn0 hbase d
    have hstep := Sval_step (n := n₀ + d + 1) (s := s) (by omega)
      (by simpa [Nat.add_sub_cancel] using ih) (by omega)
    simpa [Nat.add_assoc] using hstep

private lemma Sval_nonneg {n s : ℕ} (hn : 8 ≤ n) (hs : s ≤ n - 2) : 0 ≤ Sval n s := by
  by_cases hs4 : s ≤ 4
  · have h := Sval_mono_n (n₀ := 8) (s := s) (by omega) (by omega) (Sval_8_nonneg hs4) (n - 8)
    rwa [show 8 + (n - 8) = n by omega] at h
  · have hbase : 0 ≤ Sval (s + 2) s := by
      rcases Nat.even_or_odd s with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hkeq : s = 2 * k := by omega
        rw [hkeq]
        exact Sval_base_even (by omega)
      · rw [hk]
        exact Sval_base_odd (by omega)
    have h := Sval_mono_n (n₀ := s + 2) (s := s) (by omega) (by omega) hbase (n - (s + 2))
    rwa [show s + 2 + (n - (s + 2)) = n by omega] at h

/-! ### Part 4: Nonnegativity of D_{n, s}(z) via sign-change and Abel summation -/

private noncomputable def Dpoly (n s : ℕ) : Polynomial ℤ :=
  ∑ m₁ ∈ Finset.range (s + 1), C (cval n s m₁) * (NB m₁ * NB (s - m₁))

private def csym (n s m₁ : ℕ) : ℤ :=
  if 2 * m₁ = s then cval n s m₁ else cval n s m₁ + cval n s (s - m₁)

private lemma sum_range_sym {α : Type*} [AddCommMonoid α] (s : ℕ) (f : ℕ → α) :
    ∑ m ∈ Finset.range (s + 1), f m =
      ∑ m ∈ Finset.range (s / 2 + 1), if 2 * m = s then f m else f m + f (s - m) := by
  have hsplit : Finset.range (s + 1) =
      Finset.range (s / 2 + 1) ∪ (Finset.Ioc (s / 2) s) := by
    ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.range (s / 2 + 1)) (Finset.Ioc (s / 2) s) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_range, Finset.mem_Ioc] at hm1 hm2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hrev : ∑ m ∈ Finset.Ioc (s / 2) s, f m =
      ∑ m ∈ (Finset.range (s / 2 + 1)).filter (fun m => 2 * m ≠ s), f (s - m) := by
    refine Finset.sum_bij (fun m _ => s - m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_range] at hm ⊢
      omega
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.mem_Ioc] at hm₁ hm₂
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      refine ⟨s - m, Finset.mem_Ioc.mpr (by omega), by omega⟩
    · intro m hm
      simp only [Finset.mem_Ioc] at hm
      rw [show s - (s - m) = m by omega]
  rw [hrev, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : 2 * m = s
  · simp [h]
  · simp [h]

private lemma Sval_eq_sum_csym (n s : ℕ) :
    Sval n s = ∑ m₁ ∈ Finset.range (s / 2 + 1), csym n s m₁ := by
  rw [Sval_eq_sum, sum_range_sym]
  rfl

private lemma Dpoly_eq_sym (n s : ℕ) :
    Dpoly n s = ∑ m₁ ∈ Finset.range (s / 2 + 1), C (csym n s m₁) * (NB m₁ * NB (s - m₁)) := by
  unfold Dpoly
  rw [sum_range_sym]
  refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
  have hmle : m₁ ≤ s / 2 := by have := Finset.mem_range.mp hm₁; omega
  unfold csym
  split_ifs with h
  · rfl
  · rw [show s - (s - m₁) = m₁ by omega, mul_comm (NB (s - m₁)) (NB m₁), map_add, add_mul]

private lemma A_mul_n2_int (n m : ℕ) (h : 2 * m ≤ n + 2) :
    ((n + 2 : ℤ)) * (A (n + 1) m : ℤ) = ((n + 2 : ℤ) - 2 * m) * (A (n + 2) m : ℤ) := by
  have hm := A_succ_mul (n + 1) m
  have hq : ((n + 2 : ℕ) : ℤ) * (A (n + 1) m : ℤ) = ((n + 2 - 2 * m : ℕ) : ℤ) * (A (n + 2) m : ℤ) := by
    exact_mod_cast hm
  rw [Nat.cast_sub h] at hq
  push_cast at hq ⊢
  exact hq

private lemma A_mul_n1_n2_int (n m : ℕ) (h : 2 * m ≤ n + 2) :
    ((n + 1 : ℤ) * (n + 2 : ℤ)) * (A n m : ℤ) =
      ((n + 1 : ℤ) - 2 * m) * ((n + 2 : ℤ) - 2 * m) * (A (n + 2) m : ℤ) := by
  by_cases h1 : 2 * m ≤ n + 1
  · have hm1 := A_succ_mul n m
    have hq1 : ((n + 1 : ℕ) : ℤ) * (A n m : ℤ) = ((n + 1 - 2 * m : ℕ) : ℤ) * (A (n + 1) m : ℤ) := by
      exact_mod_cast hm1
    rw [Nat.cast_sub h1] at hq1
    push_cast at hq1
    have hq2 := A_mul_n2_int n m h
    calc
      ((n + 1 : ℤ) * (n + 2 : ℤ)) * (A n m : ℤ)
        = (n + 2 : ℤ) * ((n + 1 : ℤ) * (A n m : ℤ)) := by ring
      _ = (n + 2 : ℤ) * (((n + 1 : ℤ) - 2 * m) * (A (n + 1) m : ℤ)) := by rw [hq1]
      _ = ((n + 1 : ℤ) - 2 * m) * ((n + 2 : ℤ) * (A (n + 1) m : ℤ)) := by ring
      _ = ((n + 1 : ℤ) - 2 * m) * (((n + 2 : ℤ) - 2 * m) * (A (n + 2) m : ℤ)) := by rw [hq2]
      _ = ((n + 1 : ℤ) - 2 * m) * ((n + 2 : ℤ) - 2 * m) * (A (n + 2) m : ℤ) := by ring
  · have heq : 2 * m = n + 2 := by omega
    rw [A_eq_zero_of_lt (by omega)]
    have hzero : (n + 2 : ℤ) - 2 * m = 0 := by omega
    rw [hzero]
    simp

private lemma cval_pair_formula (n s m₁ : ℕ) (h1 : 2 * m₁ ≤ n + 2) (h2 : 2 * (s - m₁) ≤ n + 2)
    (hm : m₁ ≤ s) :
    ((n + 1 : ℤ) * (n + 2 : ℤ) ^ 2) * (cval n s m₁ + cval n s (s - m₁)) =
      (A (n + 2) m₁ : ℤ) * (A (n + 2) (s - m₁) : ℤ) *
        ((n + 2 : ℤ) * (((n + 1 : ℤ) - 2 * m₁) * ((n + 2 : ℤ) - 2 * m₁) +
            ((n + 1 : ℤ) - 2 * (s - m₁ : ℕ)) * ((n + 2 : ℤ) - 2 * (s - m₁ : ℕ))) -
          2 * (n + 1 : ℤ) * ((n + 2 : ℤ) - 2 * m₁) * ((n + 2 : ℤ) - 2 * (s - m₁ : ℕ))) := by
  set m₂ := s - m₁
  have hm2 : s - m₂ = m₁ := by omega
  unfold cval
  rw [hm2]
  have ha1 := A_mul_n1_n2_int n m₁ h1
  have ha2 := A_mul_n1_n2_int n m₂ h2
  have hb1 := A_mul_n2_int n m₁ h1
  have hb2 := A_mul_n2_int n m₂ h2
  calc
    ((n + 1 : ℤ) * (n + 2 : ℤ) ^ 2) *
        ((A n m₁ : ℤ) * A (n + 2) m₂ - A (n + 1) m₁ * A (n + 1) m₂ +
          (A n m₂ * A (n + 2) m₁ - A (n + 1) m₂ * A (n + 1) m₁))
      = (n + 2 : ℤ) * (((n + 1 : ℤ) * (n + 2 : ℤ)) * A n m₁) * A (n + 2) m₂ +
        (n + 2 : ℤ) * (((n + 1 : ℤ) * (n + 2 : ℤ)) * A n m₂) * A (n + 2) m₁ -
        2 * (n + 1 : ℤ) * ((n + 2 : ℤ) * A (n + 1) m₁) * ((n + 2 : ℤ) * A (n + 1) m₂) := by ring
    _ = (n + 2 : ℤ) * (((n + 1 : ℤ) - 2 * m₁) * ((n + 2 : ℤ) - 2 * m₁) * A (n + 2) m₁) * A (n + 2) m₂ +
        (n + 2 : ℤ) * (((n + 1 : ℤ) - 2 * m₂) * ((n + 2 : ℤ) - 2 * m₂) * A (n + 2) m₂) * A (n + 2) m₁ -
        2 * (n + 1 : ℤ) * (((n + 2 : ℤ) - 2 * m₁) * A (n + 2) m₁) *
          (((n + 2 : ℤ) - 2 * m₂) * A (n + 2) m₂) := by rw [ha1, ha2, hb1, hb2]
    _ = (A (n + 2) m₁ : ℤ) * (A (n + 2) m₂ : ℤ) *
        ((n + 2 : ℤ) * (((n + 1 : ℤ) - 2 * m₁) * ((n + 2 : ℤ) - 2 * m₁) +
            ((n + 1 : ℤ) - 2 * m₂) * ((n + 2 : ℤ) - 2 * m₂)) -
          2 * (n + 1 : ℤ) * ((n + 2 : ℤ) - 2 * m₁) * ((n + 2 : ℤ) - 2 * m₂)) := by ring

private lemma A_pos {n m : ℕ} (h : 2 * m ≤ n) : 0 < A n m := by
  unfold A
  exact Nat.mul_pos (Nat.choose_pos h) (Nat.choose_pos (by omega))

private lemma csym_sign_change {n s i j : ℕ} (hs : s ≤ n) (hij : i ≤ j) (hj : j ≤ s / 2)
    (hi : csym n s i < 0) : csym n s j ≤ 0 := by
  have hi_le : i ≤ s := by omega
  have hj_le : j ≤ s := by omega
  have h2i : 2 * i ≤ n + 2 := by omega
  have h2j : 2 * j ≤ n + 2 := by omega
  have h2si : 2 * (s - i) ≤ n + 2 := by
    by_contra hgt
    push Not at hgt
    have hz1 : cval n s i = 0 := cval_eq_zero_of_outside (Or.inr hgt)
    have hz2 : cval n s (s - i) = 0 := cval_eq_zero_of_outside (Or.inl (by omega))
    unfold csym at hi
    split_ifs at hi <;> linarith
  have h2sj : 2 * (s - j) ≤ n + 2 := by omega
  let E : ℕ → ℤ := fun m =>
    (n + 2 : ℤ) * (((n + 1 : ℤ) - 2 * m) * ((n + 2 : ℤ) - 2 * m) +
        ((n + 1 : ℤ) - 2 * (s - m : ℕ)) * ((n + 2 : ℤ) - 2 * (s - m : ℕ))) -
      2 * (n + 1 : ℤ) * ((n + 2 : ℤ) - 2 * m) * ((n + 2 : ℤ) - 2 * (s - m : ℕ))
  have hpair_i := cval_pair_formula n s i h2i h2si hi_le
  have hpair_j := cval_pair_formula n s j h2j h2sj hj_le
  have hcsym_i : cval n s i + cval n s (s - i) < 0 := by
    unfold csym at hi
    split_ifs at hi with h
    · have : s - i = i := by omega
      rw [this]; linarith
    · exact hi
  have hfac_pos : (0 : ℤ) < (n + 1 : ℤ) * (n + 2 : ℤ) ^ 2 := by positivity
  have hAi_pos : (0 : ℤ) < (A (n + 2) i : ℤ) * (A (n + 2) (s - i) : ℤ) := by
    have h1 : (0 : ℤ) < A (n + 2) i := by exact_mod_cast A_pos h2i
    have h2 : (0 : ℤ) < A (n + 2) (s - i) := by exact_mod_cast A_pos h2si
    exact mul_pos h1 h2
  have hEi_neg : E i < 0 := by
    have hprod_neg : (A (n + 2) i : ℤ) * (A (n + 2) (s - i) : ℤ) * E i < 0 := by
      rw [← hpair_i]
      exact mul_neg_of_pos_of_neg hfac_pos hcsym_i
    by_contra hge
    push Not at hge
    have : 0 ≤ (A (n + 2) i : ℤ) * (A (n + 2) (s - i) : ℤ) * E i :=
      mul_nonneg (le_of_lt hAi_pos) hge
    linarith only [hprod_neg, this]
  have hE_mono : E j ≤ E i := by
    have hdiff : 2 * (E i - E j) =
        (2 * (n : ℤ) + 3) * (4 * ((s : ℤ) - 2 * i) ^ 2 - 4 * ((s : ℤ) - 2 * j) ^ 2) := by
      dsimp only [E]
      rw [Nat.cast_sub hi_le, Nat.cast_sub hj_le]
      ring
    have hsq : 0 ≤ 4 * ((s : ℤ) - 2 * i) ^ 2 - 4 * ((s : ℤ) - 2 * j) ^ 2 := by
      have h0 : (0 : ℤ) ≤ (s : ℤ) - 2 * j := by omega
      have h1 : (s : ℤ) - 2 * j ≤ (s : ℤ) - 2 * i := by omega
      nlinarith only [h0, h1]
    have hpos : (0 : ℤ) ≤ 2 * (n : ℤ) + 3 := by positivity
    have hmul : 0 ≤ (2 * (n : ℤ) + 3) * (4 * ((s : ℤ) - 2 * i) ^ 2 - 4 * ((s : ℤ) - 2 * j) ^ 2) :=
      mul_nonneg hpos hsq
    linarith only [hdiff, hmul]
  have hEj_neg : E j ≤ 0 := le_trans hE_mono (le_of_lt hEi_neg)
  have hAj_nonneg : (0 : ℤ) ≤ (A (n + 2) j : ℤ) * (A (n + 2) (s - j) : ℤ) := by positivity
  have hpair_j_le : cval n s j + cval n s (s - j) ≤ 0 := by
    have hprod_le : ((n + 1 : ℤ) * (n + 2 : ℤ) ^ 2) * (cval n s j + cval n s (s - j)) ≤ 0 := by
      rw [hpair_j]
      exact mul_nonpos_of_nonneg_of_nonpos hAj_nonneg hEj_neg
    by_contra hgt
    push Not at hgt
    have : 0 < ((n + 1 : ℤ) * (n + 2 : ℤ) ^ 2) * (cval n s j + cval n s (s - j)) :=
      mul_pos hfac_pos hgt
    linarith only [hprod_le, this]
  unfold csym
  split_ifs with h
  · have : s - j = j := by omega
    rw [this] at hpair_j_le; linarith only [hpair_j_le]
  · exact hpair_j_le

private lemma abel_sum_identity (c : ℕ → ℤ) (P : ℕ → Polynomial ℤ) :
    ∀ M : ℕ,
      ∑ i ∈ Finset.range (M + 1), C (c i) * P i =
        C (∑ i ∈ Finset.range (M + 1), c i) * P M +
        ∑ k ∈ Finset.range M, C (∑ i ∈ Finset.range (k + 1), c i) * (P k - P (k + 1))
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, abel_sum_identity c P M]
    have hR1 : ∑ k ∈ Finset.range (M + 1), C (∑ i ∈ Finset.range (k + 1), c i) * (P k - P (k + 1)) =
        (∑ k ∈ Finset.range M, C (∑ i ∈ Finset.range (k + 1), c i) * (P k - P (k + 1))) +
        C (∑ i ∈ Finset.range (M + 1), c i) * (P M - P (M + 1)) :=
      Finset.sum_range_succ _ M
    have hR2 : C (∑ i ∈ Finset.range (M + 1 + 1), c i) =
        C (∑ i ∈ Finset.range (M + 1), c i) + C (c (M + 1)) := by
      rw [Finset.sum_range_succ, map_add]
    rw [hR1, hR2]
    ring

private lemma abel_nonneg (M : ℕ) (c : ℕ → ℤ) (P : ℕ → Polynomial ℤ)
    (hc_sign : ∀ i j, i ≤ j → j ≤ M → c i < 0 → c j ≤ 0)
    (hc_sum : 0 ≤ ∑ i ∈ Finset.range (M + 1), c i)
    (hP_nonneg : NonnegPoly (P M))
    (hP_mono : ∀ k, k < M → NonnegPoly (P k - P (k + 1))) :
    NonnegPoly (∑ i ∈ Finset.range (M + 1), C (c i) * P i) := by
  have hpref : ∀ k ≤ M, 0 ≤ ∑ i ∈ Finset.range (k + 1), c i := by
    intro k hk
    by_cases hall : ∀ i ≤ k, 0 ≤ c i
    · exact Finset.sum_nonneg fun i hi => hall i (by have := Finset.mem_range.mp hi; omega)
    · push Not at hall
      rcases hall with ⟨i₀, hi₀k, hi₀neg⟩
      have hsplit : ∑ i ∈ Finset.range (M + 1), c i =
          (∑ i ∈ Finset.range (k + 1), c i) + ∑ i ∈ Finset.Ioc k M, c i := by
        have hunion : Finset.range (M + 1) = Finset.range (k + 1) ∪ Finset.Ioc k M := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
        have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ioc k M) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_range, Finset.mem_Ioc] at hx1 hx2; omega
        rw [hunion, Finset.sum_union hdisj]
      have htail : ∑ i ∈ Finset.Ioc k M, c i ≤ 0 := by
        apply Finset.sum_nonpos
        intro j hj
        simp only [Finset.mem_Ioc] at hj
        exact hc_sign i₀ j (by omega) hj.2 hi₀neg
      linarith
  rw [abel_sum_identity]
  apply nonnegPoly_add
  · exact nonnegPoly_C_mul hc_sum hP_nonneg
  · apply nonnegPoly_sum
    intro k hk
    have hkM : k < M := Finset.mem_range.mp hk
    exact nonnegPoly_C_mul (hpref k (by omega)) (hP_mono k hkM)

private lemma Dpoly_nonneg {n s : ℕ} (hn : 8 ≤ n) (hs : s ≤ n - 2) :
    NonnegPoly (Dpoly n s) := by
  rw [Dpoly_eq_sym]
  apply abel_nonneg (s / 2) (csym n s) (fun m₁ => NB m₁ * NB (s - m₁))
  · intro i j hij hj hi
    exact csym_sign_change (by omega) hij hj hi
  · rw [← Sval_eq_sum_csym]
    exact Sval_nonneg hn hs
  · exact nonnegPoly_mul (NB_nonneg _) (NB_nonneg _)
  · intro k hk
    have hsub : s - (k + 1) = s - k - 1 := by omega
    rw [hsub]
    exact NB_mono_step (by omega)

/-! ### Part 5: Exact expansion, top-term domination, finite cases, and main theorem -/

private lemma diff_eq_sum_Dpoly (n : ℕ) :
    OMA.S_mo_491563.weightedTrinomial 1 n * OMA.S_mo_491563.weightedTrinomial 1 (n + 2) -
      OMA.S_mo_491563.weightedTrinomial 1 (n + 1) ^ 2 =
      ∑ s ∈ Finset.range (n + 2),
        (1 + X : Polynomial ℤ) ^ (2 * n + 2 - 2 * s) * (Dpoly n s).comp (X ^ 2) := by
  have hprod : ∀ a b : ℕ, a + b = 2 * n + 2 →
      OMA.S_mo_491563.weightedTrinomial 1 a * OMA.S_mo_491563.weightedTrinomial 1 b =
        ∑ s ∈ Finset.range (n + 2), (1 + X : Polynomial ℤ) ^ (2 * n + 2 - 2 * s) *
          (∑ m₁ ∈ Finset.range (s + 1),
            C ((A a m₁ : ℤ) * (A b (s - m₁) : ℤ)) * (NB m₁ * NB (s - m₁))).comp (X ^ 2) := by
    intro a b hab
    rw [weightedTrinomial_one_eq a, weightedTrinomial_one_eq b, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hR : ∑ s ∈ Finset.range (n + 2), (1 + X : Polynomial ℤ) ^ (2 * n + 2 - 2 * s) *
          (∑ m₁ ∈ Finset.range (s + 1),
            C ((A a m₁ : ℤ) * (A b (s - m₁) : ℤ)) * (NB m₁ * NB (s - m₁))).comp (X ^ 2) =
        ∑ p ∈ (Finset.range (n + 2)).sigma (fun s => Finset.range (s + 1)),
          C ((A a p.2 : ℤ) * (A b (p.1 - p.2) : ℤ)) * (1 + X : Polynomial ℤ) ^ (2 * n + 2 - 2 * p.1) *
            ((NB p.2).comp (X ^ 2) * (NB (p.1 - p.2)).comp (X ^ 2)) := by
      have hsig : ∑ s ∈ Finset.range (n + 2), ∑ m₁ ∈ Finset.range (s + 1),
            C ((A a m₁ : ℤ) * (A b (s - m₁) : ℤ)) * (1 + X : Polynomial ℤ) ^ (2 * n + 2 - 2 * s) *
              ((NB m₁).comp (X ^ 2) * (NB (s - m₁)).comp (X ^ 2)) =
          ∑ p ∈ (Finset.range (n + 2)).sigma (fun s => Finset.range (s + 1)),
            C ((A a p.2 : ℤ) * (A b (p.1 - p.2) : ℤ)) * (1 + X : Polynomial ℤ) ^ (2 * n + 2 - 2 * p.1) *
              ((NB p.2).comp (X ^ 2) * (NB (p.1 - p.2)).comp (X ^ 2)) :=
        Finset.sum_sigma' _ _ _
      rw [← hsig]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Polynomial.sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [mul_comp, C_comp, mul_comp]
      ring
    rw [hR]
    let T := (Finset.range (n + 2)).sigma (fun s => Finset.range (s + 1))
    have hfilt : ∑ p ∈ T,
        C ((A a p.2 : ℤ) * (A b (p.1 - p.2) : ℤ)) * (1 + X : Polynomial ℤ) ^ (2 * n + 2 - 2 * p.1) *
          ((NB p.2).comp (X ^ 2) * (NB (p.1 - p.2)).comp (X ^ 2)) =
        ∑ p ∈ T.filter (fun p => p.2 < a / 2 + 1 ∧ p.1 - p.2 < b / 2 + 1),
          C ((A a p.2 : ℤ) * (A b (p.1 - p.2) : ℤ)) * (1 + X : Polynomial ℤ) ^ (2 * n + 2 - 2 * p.1) *
            ((NB p.2).comp (X ^ 2) * (NB (p.1 - p.2)).comp (X ^ 2)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hnot
      have hcond : ¬ (p.2 < a / 2 + 1 ∧ p.1 - p.2 < b / 2 + 1) :=
        fun hc => hnot (Finset.mem_filter.mpr ⟨hp, hc⟩)
      by_cases h1 : p.2 < a / 2 + 1
      · have h2 : b < 2 * (p.1 - p.2) := by omega
        rw [A_eq_zero_of_lt h2]; simp
      · have h2 : a < 2 * p.2 := by omega
        rw [A_eq_zero_of_lt h2]; simp
    rw [hfilt]
    refine Finset.sum_bij (fun p _ => (⟨p.1 + p.2, p.1⟩ : Sigma fun _ : ℕ => ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [T, Finset.mem_filter, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    · intro p₁ _ p₂ _ h
      have h1 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst h
      have h2 : p₁.1 = p₂.1 := (by simpa using h : p₁.1 + p₁.2 = p₂.1 + p₂.2 ∧ p₁.1 = p₂.1).2
      ext <;> omega
    · intro q hq
      rcases q with ⟨q1, q2⟩
      simp only [T, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨(q2, q1 - q2), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]; omega
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
        omega
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      have hexp : (a - 2 * p.1) + (b - 2 * p.2) = 2 * n + 2 - 2 * (p.1 + p.2) := by omega
      have hsub : p.1 + p.2 - p.1 = p.2 := by omega
      rw [hsub, ← hexp, pow_add, map_mul]
      ring
  rw [sq, hprod n (n + 2) (by omega), hprod (n + 1) (n + 1) (by omega), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_sub, ← sub_comp]
  congr 2
  unfold Dpoly cval
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [map_sub, sub_mul]

private lemma NB_step_comp_bound {k : ℕ} (hk : 1 ≤ k) :
    NonnegPoly (C 2 * (1 + X) ^ 2 * (NB (k - 1)).comp (X ^ 2) - (NB k).comp (X ^ 2)) := by
  have h1 : NonnegPoly ((2 * (1 + X) * NB (k - 1) - NB k).comp (X ^ 2)) :=
    nonnegPoly_comp_X_sq (NB_step_bound k hk)
  have h1' : NonnegPoly (C 2 * (1 + X ^ 2) * (NB (k - 1)).comp (X ^ 2) - (NB k).comp (X ^ 2)) := by
    convert h1 using 1
    simp only [sub_comp, mul_comp, add_comp, one_comp, X_comp, ofNat_comp]
    norm_num
  have h2 : NonnegPoly (C 4 * X * (NB (k - 1)).comp (X ^ 2)) :=
    nonnegPoly_mul (nonnegPoly_C_mul (by norm_num) nonnegPoly_X) (nonnegPoly_comp_X_sq (NB_nonneg _))
  have hid : C 2 * (1 + X) ^ 2 * (NB (k - 1)).comp (X ^ 2) - (NB k).comp (X ^ 2) =
      (C 2 * (1 + X ^ 2) * (NB (k - 1)).comp (X ^ 2) - (NB k).comp (X ^ 2)) +
      C 4 * X * (NB (k - 1)).comp (X ^ 2) := by
    have hC4 : (C (4 : ℤ) : Polynomial ℤ) = 2 * C 2 := by
      rw [show (2 : Polynomial ℤ) = C 2 by simp, ← map_mul]; norm_num
    rw [hC4]
    ring
  rw [hid]
  exact nonnegPoly_add h1' h2

private lemma dom_pair_nonneg {k : ℕ} (hk : 1 ≤ k) {a b : ℤ} (hb : b ≤ 0) (hdom : 0 ≤ a + 2 * b) :
    NonnegPoly (C a * (1 + X) ^ 2 * (NB (k - 1)).comp (X ^ 2) + C b * (NB k).comp (X ^ 2)) := by
  have hid : C a * (1 + X) ^ 2 * (NB (k - 1)).comp (X ^ 2) + C b * (NB k).comp (X ^ 2) =
      C (a + 2 * b) * ((1 + X) ^ 2 * (NB (k - 1)).comp (X ^ 2)) +
      C (-b) * (C 2 * (1 + X) ^ 2 * (NB (k - 1)).comp (X ^ 2) - (NB k).comp (X ^ 2)) := by
    rw [map_add, map_mul, map_neg]
    ring
  rw [hid]
  apply nonnegPoly_add
  · exact nonnegPoly_C_mul hdom
      (nonnegPoly_mul (nonnegPoly_pow (nonnegPoly_add nonnegPoly_one nonnegPoly_X) 2)
        (nonnegPoly_comp_X_sq (NB_nonneg _)))
  · exact nonnegPoly_C_mul (by linarith) (NB_step_comp_bound hk)

private lemma diff_nonneg_even {k : ℕ} (hk : 6 ≤ k) :
    NonnegPoly (OMA.S_mo_491563.weightedTrinomial 1 (2 * k) *
      OMA.S_mo_491563.weightedTrinomial 1 (2 * k + 2) -
      OMA.S_mo_491563.weightedTrinomial 1 (2 * k + 1) ^ 2) := by
  rw [diff_eq_sum_Dpoly (2 * k)]
  -- Split range (2*k + 2) into range (2*k - 1), {2*k - 1}, {2*k}, {2*k + 1}
  have hsplit : ∑ s ∈ Finset.range (2 * k + 2),
        (1 + X : Polynomial ℤ) ^ (2 * (2 * k) + 2 - 2 * s) * (Dpoly (2 * k) s).comp (X ^ 2) =
      (∑ s ∈ Finset.range (2 * k - 1),
        (1 + X : Polynomial ℤ) ^ (2 * (2 * k) + 2 - 2 * s) * (Dpoly (2 * k) s).comp (X ^ 2)) +
      ((1 + X : Polynomial ℤ) ^ 4 * (Dpoly (2 * k) (2 * k - 1)).comp (X ^ 2) +
        (1 + X : Polynomial ℤ) ^ 2 * (Dpoly (2 * k) (2 * k)).comp (X ^ 2)) +
      (Dpoly (2 * k) (2 * k + 1)).comp (X ^ 2) := by
    have h1 : 2 * k + 2 = (2 * k - 1) + 3 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have e1 : 2 * k - 1 + 2 = 2 * k + 1 := by omega
    have e2 : 2 * k - 1 + 1 = 2 * k := by omega
    rw [e1, e2]
    have p1 : 2 * (2 * k) + 2 - 2 * (2 * k + 1) = 0 := by omega
    have p2 : 2 * (2 * k) + 2 - 2 * (2 * k) = 2 := by omega
    have p3 : 2 * (2 * k) + 2 - 2 * (2 * k - 1) = 4 := by omega
    rw [p1, p2, p3, pow_zero, one_mul]
    ring
  rw [hsplit]
  apply nonnegPoly_add
  · apply nonnegPoly_add
    · apply nonnegPoly_sum
      intro s hs
      have hslt : s < 2 * k - 1 := Finset.mem_range.mp hs
      exact nonnegPoly_mul (nonnegPoly_pow (nonnegPoly_add nonnegPoly_one nonnegPoly_X) _)
        (nonnegPoly_comp_X_sq (Dpoly_nonneg (by omega) (by omega)))
    · -- Top pair {2k - 1, 2k}
      have hD2k : Dpoly (2 * k) (2 * k) =
          C (cval (2 * k) (2 * k) (k - 1)) * (NB (k - 1) * NB (k + 1) - NB k * NB k) +
          C (cval (2 * k) (2 * k) (k - 1) + cval (2 * k) (2 * k) k) * (NB k * NB k) := by
        unfold Dpoly
        rw [sum_range_eq_sum_Icc (a := k - 1) (b := k) _ (by omega)]
        · have hI : Finset.Icc (k - 1) k = {k - 1, k} := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
          rw [hI, Finset.sum_pair (by omega)]
          rw [show 2 * k - (k - 1) = k + 1 by omega, show 2 * k - k = k by omega, map_add]
          ring
        · intro m hm hout
          rw [cval_eq_zero_of_outside (by omega)]; simp
      have hD2km1 : Dpoly (2 * k) (2 * k - 1) =
          C (cval (2 * k) (2 * k - 1) (k - 2)) * (NB (k - 2) * NB (k + 1) - NB (k - 1) * NB k) +
          C (cval (2 * k) (2 * k - 1) (k - 2) + cval (2 * k) (2 * k - 1) (k - 1) +
              cval (2 * k) (2 * k - 1) k) * (NB (k - 1) * NB k) := by
        unfold Dpoly
        rw [sum_range_eq_sum_Icc (a := k - 2) (b := k) _ (by omega)]
        · have hI : Finset.Icc (k - 2) k = {k - 2, k - 1, k} := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
          rw [hI, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
          rw [show 2 * k - 1 - (k - 2) = k + 1 by omega, show 2 * k - 1 - (k - 1) = k by omega,
            show 2 * k - 1 - k = k - 1 by omega, mul_comm (NB k) (NB (k - 1)), map_add, map_add]
          ring
        · intro m hm hout
          rw [cval_eq_zero_of_outside (by omega)]; simp
      set c_hi := cval (2 * k) (2 * k) (k - 1)
      set b := cval (2 * k) (2 * k) (k - 1) + cval (2 * k) (2 * k) k
      set d_hi := cval (2 * k) (2 * k - 1) (k - 2)
      set a := cval (2 * k) (2 * k - 1) (k - 2) + cval (2 * k) (2 * k - 1) (k - 1) +
        cval (2 * k) (2 * k - 1) k
      have hne : (k + 1 : ℚ) ≠ 0 := by positivity
      set B : ℚ := (A (2 * k) k : ℚ)
      have hc_hi_eq : (c_hi : ℚ) = ((k : ℚ) ^ 2 * (2 * k + 1) / (k + 1)) * B ^ 2 := by
        dsimp only [c_hi, cval]
        rw [show 2 * k - (k - 1) = k + 1 by omega]
        push_cast
        rw [Arat_0_m1 (by omega), Arat_2_p1, A_eq_zero_of_lt (n := 2 * k + 1) (m := k + 1) (by omega)]
        simp only [Nat.cast_zero, mul_zero, sub_zero]
        field_simp [hne]; ring
      have hb_eq : (b : ℚ) = -((k : ℚ) * (2 * k + 1) / (k + 1)) * B ^ 2 := by
        dsimp only [b, cval]
        rw [show 2 * k - (k - 1) = k + 1 by omega, show 2 * k - k = k by omega]
        push_cast
        rw [Arat_0_m1 (by omega), Arat_2_p1, A_eq_zero_of_lt (n := 2 * k + 1) (m := k + 1) (by omega),
          Arat_2_0, Arat_1_0]
        simp only [Nat.cast_zero, mul_zero, sub_zero]
        field_simp [hne]; ring
      have hd_hi_eq : (d_hi : ℚ) = ((k : ℚ) ^ 2 * (k - 1) ^ 2 * (2 * k + 1) / (12 * (k + 1))) * B ^ 2 := by
        dsimp only [d_hi, cval]
        rw [show 2 * k - 1 - (k - 2) = k + 1 by omega]
        push_cast
        rw [Arat_0_m2 (by omega), Arat_2_p1, A_eq_zero_of_lt (n := 2 * k + 1) (m := k + 1) (by omega)]
        simp only [Nat.cast_zero, mul_zero, sub_zero]
        field_simp [hne]; ring
      have ha_eq : (a : ℚ) = ((k : ℚ) ^ 2 * (2 * k + 1) / (3 * (k + 1))) * B ^ 2 := by
        dsimp only [a, cval]
        rw [show 2 * k - 1 - (k - 2) = k + 1 by omega, show 2 * k - 1 - (k - 1) = k by omega,
          show 2 * k - 1 - k = k - 1 by omega]
        push_cast
        rw [Arat_0_m2 (by omega), Arat_2_p1, A_eq_zero_of_lt (n := 2 * k + 1) (m := k + 1) (by omega),
          Arat_0_m1 (by omega), Arat_2_0, Arat_1_m1 (by omega), Arat_1_0, Arat_2_m1 (by omega)]
        simp only [Nat.cast_zero, mul_zero, sub_zero]
        field_simp [hne]; ring
      have hc_hi_nn : 0 ≤ c_hi := by
        suffices (0 : ℚ) ≤ (c_hi : ℚ) by exact_mod_cast this
        rw [hc_hi_eq]; positivity
      have hd_hi_nn : 0 ≤ d_hi := by
        suffices (0 : ℚ) ≤ (d_hi : ℚ) by exact_mod_cast this
        rw [hd_hi_eq]
        have hk1 : (0 : ℚ) ≤ (k : ℚ) - 1 := by
          have : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (show 1 ≤ k by omega)
          linarith
        positivity
      have hb_le : b ≤ 0 := by
        suffices (b : ℚ) ≤ 0 by exact_mod_cast this
        rw [hb_eq]
        have : (0 : ℚ) ≤ ((k : ℚ) * (2 * k + 1) / (k + 1)) * B ^ 2 := by positivity
        linarith
      have hdom : 0 ≤ a + 2 * b := by
        suffices (0 : ℚ) ≤ (a : ℚ) + 2 * (b : ℚ) by exact_mod_cast this
        rw [ha_eq, hb_eq]
        have hid : ((k : ℚ) ^ 2 * (2 * k + 1) / (3 * (k + 1))) * B ^ 2 +
            2 * (-((k : ℚ) * (2 * k + 1) / (k + 1)) * B ^ 2) =
            ((k : ℚ) * ((k : ℚ) - 6) * (2 * k + 1) / (3 * (k + 1))) * B ^ 2 := by
          field_simp [hne]; ring
        rw [hid]
        have hk6 : (0 : ℚ) ≤ (k : ℚ) - 6 := by
          have : (6 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
          linarith
        positivity
      rw [hD2k, hD2km1]
      have hre : (1 + X : Polynomial ℤ) ^ 4 *
            (C d_hi * (NB (k - 2) * NB (k + 1) - NB (k - 1) * NB k) +
              C a * (NB (k - 1) * NB k)).comp (X ^ 2) +
          (1 + X : Polynomial ℤ) ^ 2 *
            (C c_hi * (NB (k - 1) * NB (k + 1) - NB k * NB k) +
              C b * (NB k * NB k)).comp (X ^ 2) =
          (1 + X : Polynomial ℤ) ^ 4 * (C d_hi * (NB (k - 2) * NB (k + 1) - NB (k - 1) * NB k)).comp (X ^ 2) +
          (1 + X : Polynomial ℤ) ^ 2 * (C c_hi * (NB (k - 1) * NB (k + 1) - NB k * NB k)).comp (X ^ 2) +
          (1 + X : Polynomial ℤ) ^ 2 * (NB k).comp (X ^ 2) *
            (C a * (1 + X) ^ 2 * (NB (k - 1)).comp (X ^ 2) + C b * (NB k).comp (X ^ 2)) := by
        simp only [add_comp, mul_comp, C_comp]
        ring
      rw [hre]
      apply nonnegPoly_add
      · apply nonnegPoly_add
        · exact nonnegPoly_mul (nonnegPoly_pow (nonnegPoly_add nonnegPoly_one nonnegPoly_X) 4)
            (nonnegPoly_comp_X_sq (nonnegPoly_C_mul hd_hi_nn
              (by simpa [show k - 2 + 1 = k - 1 by omega] using NB_mono_step (m₁ := k - 2) (m₂ := k + 1) (by omega))))
        · exact nonnegPoly_mul (nonnegPoly_pow (nonnegPoly_add nonnegPoly_one nonnegPoly_X) 2)
            (nonnegPoly_comp_X_sq (nonnegPoly_C_mul hc_hi_nn
              (by simpa [show k - 1 + 1 = k by omega] using NB_mono_step (m₁ := k - 1) (m₂ := k + 1) (by omega))))
      · exact nonnegPoly_mul
          (nonnegPoly_mul (nonnegPoly_pow (nonnegPoly_add nonnegPoly_one nonnegPoly_X) 2)
            (nonnegPoly_comp_X_sq (NB_nonneg k)))
          (dom_pair_nonneg (by omega) hb_le hdom)
  · -- s = 2*k + 1: single positive term m₁ = k
    apply nonnegPoly_comp_X_sq
    unfold Dpoly
    rw [sum_range_eq_sum_Icc (a := k) (b := k) _ (by omega)]
    · rw [Finset.Icc_self, Finset.sum_singleton, show 2 * k + 1 - k = k + 1 by omega]
      have hc : 0 ≤ cval (2 * k) (2 * k + 1) k := by
        unfold cval
        rw [show 2 * k + 1 - k = k + 1 by omega,
          A_eq_zero_of_lt (n := 2 * k + 1) (m := k + 1) (by omega)]
        simp only [Nat.cast_zero, mul_zero, sub_zero]
        positivity
      exact nonnegPoly_C_mul hc (nonnegPoly_mul (NB_nonneg _) (NB_nonneg _))
    · intro m hm hout
      rw [cval_eq_zero_of_outside (by omega)]; simp

private lemma diff_nonneg_odd {k : ℕ} (hk : 6 ≤ k) :
    NonnegPoly (OMA.S_mo_491563.weightedTrinomial 1 (2 * k + 1) *
      OMA.S_mo_491563.weightedTrinomial 1 (2 * k + 3) -
      OMA.S_mo_491563.weightedTrinomial 1 (2 * k + 2) ^ 2) := by
  rw [diff_eq_sum_Dpoly (2 * k + 1)]
  have hsplit : ∑ s ∈ Finset.range (2 * k + 3),
        (1 + X : Polynomial ℤ) ^ (2 * (2 * k + 1) + 2 - 2 * s) * (Dpoly (2 * k + 1) s).comp (X ^ 2) =
      (∑ s ∈ Finset.range (2 * k - 1),
        (1 + X : Polynomial ℤ) ^ (2 * (2 * k + 1) + 2 - 2 * s) * (Dpoly (2 * k + 1) s).comp (X ^ 2)) +
      ((1 + X : Polynomial ℤ) ^ 6 * (Dpoly (2 * k + 1) (2 * k - 1)).comp (X ^ 2) +
        (1 + X : Polynomial ℤ) ^ 4 * (Dpoly (2 * k + 1) (2 * k)).comp (X ^ 2)) +
      ((1 + X : Polynomial ℤ) ^ 2 * (Dpoly (2 * k + 1) (2 * k + 1)).comp (X ^ 2) +
        (Dpoly (2 * k + 1) (2 * k + 2)).comp (X ^ 2)) := by
    have h1 : 2 * k + 3 = (2 * k - 1) + 4 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [show 2 * k - 1 + 3 = 2 * k + 2 by omega, show 2 * k - 1 + 2 = 2 * k + 1 by omega,
      show 2 * k - 1 + 1 = 2 * k by omega]
    rw [show 2 * (2 * k + 1) + 2 - 2 * (2 * k + 2) = 0 by omega,
      show 2 * (2 * k + 1) + 2 - 2 * (2 * k + 1) = 2 by omega,
      show 2 * (2 * k + 1) + 2 - 2 * (2 * k) = 4 by omega,
      show 2 * (2 * k + 1) + 2 - 2 * (2 * k - 1) = 6 by omega, pow_zero, one_mul]
    ring
  rw [hsplit]
  have hne : (k + 1 : ℚ) ≠ 0 := by positivity
  set B : ℚ := (A (2 * k) k : ℚ)
  apply nonnegPoly_add
  · apply nonnegPoly_add
    · apply nonnegPoly_sum
      intro s hs
      have hslt : s < 2 * k - 1 := Finset.mem_range.mp hs
      exact nonnegPoly_mul (nonnegPoly_pow (nonnegPoly_add nonnegPoly_one nonnegPoly_X) _)
        (nonnegPoly_comp_X_sq (Dpoly_nonneg (by omega) (by omega)))
    · -- Pair {2k - 1, 2k}
      have hD2k : Dpoly (2 * k + 1) (2 * k) =
          C (cval (2 * k + 1) (2 * k) (k - 1) + cval (2 * k + 1) (2 * k) (k + 1)) *
            (NB (k - 1) * NB (k + 1) - NB k * NB k) +
          C (cval (2 * k + 1) (2 * k) (k - 1) + cval (2 * k + 1) (2 * k) k +
              cval (2 * k + 1) (2 * k) (k + 1)) * (NB k * NB k) := by
        unfold Dpoly
        rw [sum_range_eq_sum_Icc (a := k - 1) (b := k + 1) _ (by omega)]
        · have hI : Finset.Icc (k - 1) (k + 1) = {k - 1, k, k + 1} := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
          rw [hI, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
          rw [show 2 * k - (k - 1) = k + 1 by omega, show 2 * k - k = k by omega,
            show 2 * k - (k + 1) = k - 1 by omega, mul_comm (NB (k + 1)) (NB (k - 1)),
            map_add, map_add, map_add]
          ring
        · intro m hm hout
          rw [cval_eq_zero_of_outside (by omega)]; simp
      have hD2km1 : Dpoly (2 * k + 1) (2 * k - 1) =
          C (cval (2 * k + 1) (2 * k - 1) (k - 2) + cval (2 * k + 1) (2 * k - 1) (k + 1)) *
            (NB (k - 2) * NB (k + 1) - NB (k - 1) * NB k) +
          C (cval (2 * k + 1) (2 * k - 1) (k - 2) + cval (2 * k + 1) (2 * k - 1) (k - 1) +
              cval (2 * k + 1) (2 * k - 1) k + cval (2 * k + 1) (2 * k - 1) (k + 1)) *
            (NB (k - 1) * NB k) := by
        unfold Dpoly
        rw [sum_range_eq_sum_Icc (a := k - 2) (b := k + 1) _ (by omega)]
        · have hI : Finset.Icc (k - 2) (k + 1) = {k - 2, k - 1, k, k + 1} := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
          rw [hI, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
            Finset.sum_pair (by omega)]
          rw [show 2 * k - 1 - (k - 2) = k + 1 by omega, show 2 * k - 1 - (k - 1) = k by omega,
            show 2 * k - 1 - k = k - 1 by omega, show 2 * k - 1 - (k + 1) = k - 2 by omega,
            mul_comm (NB k) (NB (k - 1)), mul_comm (NB (k + 1)) (NB (k - 2)),
            map_add, map_add, map_add, map_add]
          ring
        · intro m hm hout
          rw [cval_eq_zero_of_outside (by omega)]; simp
      set c_hi := cval (2 * k + 1) (2 * k) (k - 1) + cval (2 * k + 1) (2 * k) (k + 1)
      set b := cval (2 * k + 1) (2 * k) (k - 1) + cval (2 * k + 1) (2 * k) k +
        cval (2 * k + 1) (2 * k) (k + 1)
      set d_hi := cval (2 * k + 1) (2 * k - 1) (k - 2) + cval (2 * k + 1) (2 * k - 1) (k + 1)
      set a := cval (2 * k + 1) (2 * k - 1) (k - 2) + cval (2 * k + 1) (2 * k - 1) (k - 1) +
        cval (2 * k + 1) (2 * k - 1) k + cval (2 * k + 1) (2 * k - 1) (k + 1)
      have hc_hi_eq : (c_hi : ℚ) = ((2 * k + 1 : ℚ) ^ 2 * k ^ 2 * (k + 2) / (3 * (k + 1))) * B ^ 2 := by
        dsimp only [c_hi, cval]
        rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
          show 2 * k - (k - 1) = k + 1 by omega, show 2 * k - (k + 1) = k - 1 by omega]
        push_cast
        rw [Arat_1_m1 (by omega), Arat_3_p1, Arat_2_m1 (by omega), Arat_2_p1,
          A_eq_zero_of_lt (n := 2 * k + 1) (m := k + 1) (by omega)]
        simp only [Nat.cast_zero, zero_mul, zero_sub]
        field_simp [hne]; ring
      have hb_eq : (b : ℚ) = -((k : ℚ) * (2 * k + 1) ^ 2 / (3 * (k + 1))) * B ^ 2 := by
        dsimp only [b, cval]
        rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
          show 2 * k - (k - 1) = k + 1 by omega, show 2 * k - k = k by omega,
          show 2 * k - (k + 1) = k - 1 by omega]
        push_cast
        rw [Arat_1_m1 (by omega), Arat_3_p1, Arat_2_m1 (by omega), Arat_2_p1,
          Arat_1_0, Arat_3_0, Arat_2_0,
          A_eq_zero_of_lt (n := 2 * k + 1) (m := k + 1) (by omega)]
        simp only [Nat.cast_zero, zero_mul, zero_sub]
        field_simp [hne]; ring
      have hd_hi_eq : (d_hi : ℚ) =
          ((2 * k + 1 : ℚ) ^ 2 * k ^ 2 * (k - 1) ^ 2 * (4 * k + 7) / (180 * (k + 1))) * B ^ 2 := by
        dsimp only [d_hi, cval]
        rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
          show 2 * k - 1 - (k - 2) = k + 1 by omega, show 2 * k - 1 - (k + 1) = k - 2 by omega]
        push_cast
        rw [Arat_1_m2 (by omega), Arat_3_p1, Arat_2_m2 (by omega), Arat_2_p1,
          A_eq_zero_of_lt (n := 2 * k + 1) (m := k + 1) (by omega)]
        simp only [Nat.cast_zero, zero_mul, zero_sub]
        field_simp [hne]; ring
      have ha_eq : (a : ℚ) =
          ((4 * (k : ℚ) ^ 6 + 24 * k ^ 5 + 37 * k ^ 4 + 21 * k ^ 3 + 4 * k ^ 2) /
            (45 * (k + 1) ^ 2)) * B ^ 2 := by
        dsimp only [a, cval]
        rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
          show 2 * k - 1 - (k - 2) = k + 1 by omega, show 2 * k - 1 - (k - 1) = k by omega,
          show 2 * k - 1 - k = k - 1 by omega, show 2 * k - 1 - (k + 1) = k - 2 by omega]
        push_cast
        rw [Arat_1_m2 (by omega), Arat_3_p1, Arat_2_m2 (by omega), Arat_2_p1,
          Arat_1_m1 (by omega), Arat_3_0, Arat_2_m1 (by omega), Arat_2_0,
          Arat_1_0, Arat_3_m1 (by omega),
          A_eq_zero_of_lt (n := 2 * k + 1) (m := k + 1) (by omega)]
        simp only [Nat.cast_zero, zero_mul, zero_sub]
        field_simp [hne]; ring
      have hc_hi_nn : 0 ≤ c_hi := by
        suffices (0 : ℚ) ≤ (c_hi : ℚ) by exact_mod_cast this
        rw [hc_hi_eq]; positivity
      have hd_hi_nn : 0 ≤ d_hi := by
        suffices (0 : ℚ) ≤ (d_hi : ℚ) by exact_mod_cast this
        rw [hd_hi_eq]
        have hk1 : (0 : ℚ) ≤ (k : ℚ) - 1 := by
          have : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (show 1 ≤ k by omega)
          linarith
        positivity
      have hb_le : b ≤ 0 := by
        suffices (b : ℚ) ≤ 0 by exact_mod_cast this
        rw [hb_eq]
        have : (0 : ℚ) ≤ ((k : ℚ) * (2 * k + 1) ^ 2 / (3 * (k + 1))) * B ^ 2 := by positivity
        linarith
      have hdom : 0 ≤ a + 2 * b := by
        suffices (0 : ℚ) ≤ (a : ℚ) + 2 * (b : ℚ) by exact_mod_cast this
        rw [ha_eq, hb_eq]
        set m : ℚ := (k : ℚ) - 4
        have hm : 0 ≤ m := by
          have : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (show 4 ≤ k by omega)
          linarith
        have hk_eq : (k : ℚ) = m + 4 := by ring
        have hid : ((4 * (k : ℚ) ^ 6 + 24 * k ^ 5 + 37 * k ^ 4 + 21 * k ^ 3 + 4 * k ^ 2) /
              (45 * (k + 1) ^ 2)) * B ^ 2 +
            2 * (-((k : ℚ) * (2 * k + 1) ^ 2 / (3 * (k + 1))) * B ^ 2) =
            B ^ 2 / (45 * (k + 1) ^ 2) *
              (4 * m ^ 6 + 120 * m ^ 5 + 1357 * m ^ 4 + 7413 * m ^ 3 +
                19978 * m ^ 2 + 22338 * m + 3240) := by
          field_simp [hne]; rw [hk_eq]; ring
        rw [hid]; positivity
      rw [hD2k, hD2km1]
      have hre : (1 + X : Polynomial ℤ) ^ 6 *
            (C d_hi * (NB (k - 2) * NB (k + 1) - NB (k - 1) * NB k) +
              C a * (NB (k - 1) * NB k)).comp (X ^ 2) +
          (1 + X : Polynomial ℤ) ^ 4 *
            (C c_hi * (NB (k - 1) * NB (k + 1) - NB k * NB k) +
              C b * (NB k * NB k)).comp (X ^ 2) =
          (1 + X : Polynomial ℤ) ^ 6 * (C d_hi * (NB (k - 2) * NB (k + 1) - NB (k - 1) * NB k)).comp (X ^ 2) +
          (1 + X : Polynomial ℤ) ^ 4 * (C c_hi * (NB (k - 1) * NB (k + 1) - NB k * NB k)).comp (X ^ 2) +
          (1 + X : Polynomial ℤ) ^ 4 * (NB k).comp (X ^ 2) *
            (C a * (1 + X) ^ 2 * (NB (k - 1)).comp (X ^ 2) + C b * (NB k).comp (X ^ 2)) := by
        simp only [add_comp, mul_comp, C_comp]
        ring
      rw [hre]
      apply nonnegPoly_add
      · apply nonnegPoly_add
        · exact nonnegPoly_mul (nonnegPoly_pow (nonnegPoly_add nonnegPoly_one nonnegPoly_X) 6)
            (nonnegPoly_comp_X_sq (nonnegPoly_C_mul hd_hi_nn
              (by simpa [show k - 2 + 1 = k - 1 by omega] using NB_mono_step (m₁ := k - 2) (m₂ := k + 1) (by omega))))
        · exact nonnegPoly_mul (nonnegPoly_pow (nonnegPoly_add nonnegPoly_one nonnegPoly_X) 4)
            (nonnegPoly_comp_X_sq (nonnegPoly_C_mul hc_hi_nn
              (by simpa [show k - 1 + 1 = k by omega] using NB_mono_step (m₁ := k - 1) (m₂ := k + 1) (by omega))))
      · exact nonnegPoly_mul
          (nonnegPoly_mul (nonnegPoly_pow (nonnegPoly_add nonnegPoly_one nonnegPoly_X) 4)
            (nonnegPoly_comp_X_sq (NB_nonneg k)))
          (dom_pair_nonneg (by omega) hb_le hdom)
  · -- Top pair {2k + 1, 2k + 2}
    have hD2kp1 : Dpoly (2 * k + 1) (2 * k + 1) =
        C (cval (2 * k + 1) (2 * k + 1) k + cval (2 * k + 1) (2 * k + 1) (k + 1)) *
          (NB k * NB (k + 1)) := by
      unfold Dpoly
      rw [sum_range_eq_sum_Icc (a := k) (b := k + 1) _ (by omega)]
      · have hI : Finset.Icc k (k + 1) = {k, k + 1} := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [hI, Finset.sum_pair (by omega)]
        rw [show 2 * k + 1 - k = k + 1 by omega, show 2 * k + 1 - (k + 1) = k by omega,
          mul_comm (NB (k + 1)) (NB k), map_add]
        ring
      · intro m hm hout
        rw [cval_eq_zero_of_outside (by omega)]; simp
    have hD2kp2 : Dpoly (2 * k + 1) (2 * k + 2) =
        C (cval (2 * k + 1) (2 * k + 2) (k + 1)) * (NB (k + 1) * NB (k + 1)) := by
      unfold Dpoly
      rw [sum_range_eq_sum_Icc (a := k + 1) (b := k + 1) _ (by omega)]
      · rw [Finset.Icc_self, Finset.sum_singleton, show 2 * k + 2 - (k + 1) = k + 1 by omega]
      · intro m hm hout
        rw [cval_eq_zero_of_outside (by omega)]; simp
    set a := cval (2 * k + 1) (2 * k + 1) k + cval (2 * k + 1) (2 * k + 1) (k + 1)
    set b := cval (2 * k + 1) (2 * k + 2) (k + 1)
    have ha_eq : (a : ℚ) = (2 * (2 * k + 1 : ℚ) ^ 2 / (k + 1)) * B ^ 2 := by
      dsimp only [a, cval]
      rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
        show 2 * k + 1 - k = k + 1 by omega, show 2 * k + 1 - (k + 1) = k by omega]
      push_cast
      rw [Arat_1_0, Arat_3_p1, Arat_2_0, Arat_2_p1,
        A_eq_zero_of_lt (n := 2 * k + 1) (m := k + 1) (by omega)]
      simp only [Nat.cast_zero, zero_mul, zero_sub]
      field_simp [hne]; ring
    have hb_eq : (b : ℚ) = -(4 * (2 * k + 1 : ℚ) ^ 2 / (k + 1) ^ 2) * B ^ 2 := by
      dsimp only [b, cval]
      rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
        show 2 * k + 2 - (k + 1) = k + 1 by omega]
      push_cast
      rw [A_eq_zero_of_lt (n := 2 * k + 1) (m := k + 1) (by omega), Arat_2_p1]
      simp only [Nat.cast_zero, zero_mul, zero_sub]
      field_simp [hne]; ring
    have hb_le : b ≤ 0 := by
      suffices (b : ℚ) ≤ 0 by exact_mod_cast this
      rw [hb_eq]
      have : (0 : ℚ) ≤ (4 * (2 * k + 1 : ℚ) ^ 2 / (k + 1) ^ 2) * B ^ 2 := by positivity
      linarith
    have hdom : 0 ≤ a + 2 * b := by
      suffices (0 : ℚ) ≤ (a : ℚ) + 2 * (b : ℚ) by exact_mod_cast this
      rw [ha_eq, hb_eq]
      have hid : (2 * (2 * k + 1 : ℚ) ^ 2 / (k + 1)) * B ^ 2 +
          2 * (-(4 * (2 * k + 1 : ℚ) ^ 2 / (k + 1) ^ 2) * B ^ 2) =
          (2 * ((k : ℚ) - 3) * (2 * k + 1) ^ 2 / (k + 1) ^ 2) * B ^ 2 := by
        field_simp [hne]; ring
      rw [hid]
      have hk3 : (0 : ℚ) ≤ (k : ℚ) - 3 := by
        have : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (show 3 ≤ k by omega)
        linarith
      positivity
    rw [hD2kp1, hD2kp2]
    have hre : (1 + X : Polynomial ℤ) ^ 2 * (C a * (NB k * NB (k + 1))).comp (X ^ 2) +
          (C b * (NB (k + 1) * NB (k + 1))).comp (X ^ 2) =
        (NB (k + 1)).comp (X ^ 2) *
          (C a * (1 + X) ^ 2 * (NB ((k + 1) - 1)).comp (X ^ 2) + C b * (NB (k + 1)).comp (X ^ 2)) := by
      simp only [mul_comp, C_comp, Nat.add_sub_cancel]
      ring
    rw [hre]
    exact nonnegPoly_mul (nonnegPoly_comp_X_sq (NB_nonneg (k + 1)))
      (dom_pair_nonneg (k := k + 1) (by omega) hb_le hdom)

private def wtCoeff (n k : ℕ) : ℤ :=
  if k ≤ n then
    ((n.choose k * OMA.S_mo_491563.centralTrinomial k *
      OMA.S_mo_491563.centralTrinomial (n - k) : ℕ) : ℤ)
  else 0

private lemma coeff_weightedTrinomial_one (n k : ℕ) :
    (OMA.S_mo_491563.weightedTrinomial 1 n).coeff k = wtCoeff n k := by
  unfold OMA.S_mo_491563.weightedTrinomial wtCoeff
  rw [finsetSum_coeff]
  by_cases hkn : k ≤ n
  · rw [if_pos hkn, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; rw [coeff_monomial, if_neg hjk]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hkn, Finset.sum_eq_zero]
    intro j hj
    have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
    rw [coeff_monomial, if_neg hjk]

private def diffCoeff (n k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1),
    (wtCoeff n i * wtCoeff (n + 2) (k - i) - wtCoeff (n + 1) i * wtCoeff (n + 1) (k - i))

private lemma coeff_diff_eq (n k : ℕ) :
    (OMA.S_mo_491563.weightedTrinomial 1 n * OMA.S_mo_491563.weightedTrinomial 1 (n + 2) -
      OMA.S_mo_491563.weightedTrinomial 1 (n + 1) ^ 2).coeff k = diffCoeff n k := by
  unfold diffCoeff
  rw [sq, coeff_sub, coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
  · intro x hx
    have := Finset.mem_antidiagonal.mp hx
    exact Finset.mem_range.mpr (by omega)
  · intro x₁ hx₁ x₂ hx₂ h
    have h1 := Finset.mem_antidiagonal.mp hx₁
    have h2 := Finset.mem_antidiagonal.mp hx₂
    ext <;> omega
  · intro i hi
    have := Finset.mem_range.mp hi
    exact ⟨(i, k - i), Finset.mem_antidiagonal.mpr (by omega), rfl⟩
  · intro x hx
    have h := Finset.mem_antidiagonal.mp hx
    have hx2 : x.2 = k - x.1 := by omega
    rw [hx2, coeff_weightedTrinomial_one, coeff_weightedTrinomial_one,
      coeff_weightedTrinomial_one, coeff_weightedTrinomial_one]

private lemma diffCoeff_eq_zero_of_gt {n k : ℕ} (hk : 2 * n + 2 < k) : diffCoeff n k = 0 := by
  unfold diffCoeff wtCoeff
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h1 : i ≤ n + 1
  · have h2 : ¬ (k - i ≤ n + 1) := by omega
    by_cases h3 : i ≤ n
    · have h4 : ¬ (k - i ≤ n + 2) := by omega
      simp [h1, h2, h3, h4]
    · simp [h1, h2, h3]
  · have h3 : ¬ (i ≤ n) := by omega
    simp [h1, h3]

private def fastCT (n : ℕ) : ℕ :=
  (List.range (n / 2 + 1)).foldl (fun acc k => acc + fastChoose n (2 * k) * fastChoose (2 * k) k) 0

private lemma foldl_add_init (l : List ℕ) (f : ℕ → ℕ) (a : ℕ) :
    l.foldl (fun acc x => acc + f x) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma fastCT_eq (n : ℕ) : fastCT n = OMA.S_mo_491563.centralTrinomial n := by
  unfold fastCT OMA.S_mo_491563.centralTrinomial
  rw [foldl_add_init, zero_add]
  have h1 : ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * (2 * k).choose k =
      ((List.range (n / 2 + 1)).map (fun k => n.choose (2 * k) * (2 * k).choose k)).sum := by
    rw [Finset.range_eq_Ico]
    induction (n / 2 + 1) with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        ← ih, ← Finset.range_eq_Ico, ← Finset.range_eq_Ico, Finset.sum_range_succ]
  rw [h1]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [fastChoose_eq, fastChoose_eq]

private def ctSmall : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 3
  | 3 => 7
  | 4 => 19
  | 5 => 51
  | 6 => 141
  | 7 => 393
  | 8 => 1107
  | 9 => 3139
  | 10 => 8953
  | 11 => 25653
  | 12 => 73789
  | 13 => 212941
  | _ => 0

private lemma ctSmall_eq : ∀ k ≤ 13, OMA.S_mo_491563.centralTrinomial k = ctSmall k := by
  intro k hk
  rw [← fastCT_eq]
  interval_cases k <;> decide

private def fastWtCoeff (n k : ℕ) : ℤ :=
  if k ≤ n then ((fastChoose n k * ctSmall k * ctSmall (n - k) : ℕ) : ℤ) else 0

private lemma fastWtCoeff_eq {n k : ℕ} (hn : n ≤ 13) : fastWtCoeff n k = wtCoeff n k := by
  unfold fastWtCoeff wtCoeff
  split_ifs with hkn
  · rw [fastChoose_eq, ctSmall_eq k (by omega), ctSmall_eq (n - k) (by omega)]
  · rfl

private def fastDiffCoeff (n k : ℕ) : ℤ :=
  sumUpTo (fun i => fastWtCoeff n i * fastWtCoeff (n + 2) (k - i) -
    fastWtCoeff (n + 1) i * fastWtCoeff (n + 1) (k - i)) k

private lemma fastDiffCoeff_eq {n k : ℕ} (hn : n ≤ 11) : fastDiffCoeff n k = diffCoeff n k := by
  unfold fastDiffCoeff diffCoeff
  rw [sum_range_succ_eq_sumUpTo]
  congr 1
  funext i
  rw [fastWtCoeff_eq (by omega), fastWtCoeff_eq (by omega), fastWtCoeff_eq (by omega),
    fastWtCoeff_eq (by omega)]

private def checkAllK (n : ℕ) : ℕ → Bool
  | 0 => decide (0 ≤ fastDiffCoeff n 0)
  | k + 1 => checkAllK n k && decide (0 ≤ fastDiffCoeff n (k + 1))

private lemma checkAllK_sound (n : ℕ) :
    ∀ m : ℕ, checkAllK n m = true → ∀ k ≤ m, 0 ≤ fastDiffCoeff n k
  | 0, h, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simpa [checkAllK] using h
  | m + 1, h, k, hk => by
    simp only [checkAllK, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hkm : k ≤ m
    · exact checkAllK_sound n m h.1 k hkm
    · have hkeq : k = m + 1 := by omega
      subst hkeq; exact h.2

private lemma fastDiffCoeff_small_check :
    checkAllK 4 10 = true ∧ checkAllK 5 12 = true ∧ checkAllK 6 14 = true ∧
    checkAllK 7 16 = true ∧ checkAllK 8 18 = true ∧ checkAllK 9 20 = true ∧
    checkAllK 10 22 = true ∧ checkAllK 11 24 = true := by
  decide

private lemma diff_nonneg_small {n : ℕ} (h4 : 4 ≤ n) (h11 : n ≤ 11) :
    NonnegPoly (OMA.S_mo_491563.weightedTrinomial 1 n *
      OMA.S_mo_491563.weightedTrinomial 1 (n + 2) -
      OMA.S_mo_491563.weightedTrinomial 1 (n + 1) ^ 2) := by
  intro k
  rw [coeff_diff_eq]
  by_cases hk : k ≤ 2 * n + 2
  · rw [← fastDiffCoeff_eq h11]
    have hchk := fastDiffCoeff_small_check
    interval_cases n
    · exact checkAllK_sound 4 10 hchk.1 k hk
    · exact checkAllK_sound 5 12 hchk.2.1 k hk
    · exact checkAllK_sound 6 14 hchk.2.2.1 k hk
    · exact checkAllK_sound 7 16 hchk.2.2.2.1 k hk
    · exact checkAllK_sound 8 18 hchk.2.2.2.2.1 k hk
    · exact checkAllK_sound 9 20 hchk.2.2.2.2.2.1 k hk
    · exact checkAllK_sound 10 22 hchk.2.2.2.2.2.2.1 k hk
    · exact checkAllK_sound 11 24 hchk.2.2.2.2.2.2.2 k hk
  · rw [diffCoeff_eq_zero_of_gt (by omega)]

end OMA.Proof_mo_491563_H3

theorem OMA.solution : OMA.R_mo_491563_R1.H3 := by
  intro n hn k
  by_cases h12 : 12 ≤ n
  · rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hmeq : n = 2 * m := by omega
      rw [hmeq]
      exact OMA.Proof_mo_491563_H3.diff_nonneg_even (by omega) k
    · rw [hm]
      exact OMA.Proof_mo_491563_H3.diff_nonneg_odd (by omega) k
  · exact OMA.Proof_mo_491563_H3.diff_nonneg_small hn (by omega) k

