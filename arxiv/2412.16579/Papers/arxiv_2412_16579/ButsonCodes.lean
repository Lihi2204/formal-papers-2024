module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Andrés Armario, Ronan Egan, Hadi
   Kharaghani, Padraig Ó Catháin, "A generalisation of bent vectors for Butson Hadamard
   matrices", arXiv:2412.16579v2, https://arxiv.org/abs/2412.16579, DOI:
   https://doi.org/10.1007/s12095-026-00922-x. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16579.Basic
public import PaperLib.InformationTheory.Coding.ButsonCode

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic

/-!
# On the Covering Radius of Butson Codes

Formalization of Section 5 (`arXiv:2412.16579v2`), on canonical carriers under standard Lean
axioms:

1. **First-order Reed--Muller codes `R_q(1, m)`**: length `q^m` (`reedMuller_one_length`),
   cardinality `q^(m+1)` (dimension `m + 1`), true minimum Hamming distance
   `(q - 1) * q^(m - 1)` for `1 ≤ m` (correcting the `q^(m - 1)` formula stated for general `q`,
   with counterexample at `q = 3, m = 1`), and Schmidt's exact covering radius formula for even
   `m ≥ 2` (with counterexample at `m = 0, q = 3`).
2. **Butson codes `R_H`, `C_H` and `formaLogMatrix`**: explicit enumeration and `(4, 32, 2)`
   parameters of the `BH(4, 8)` code.
3. **Leducq's covering radius bounds**: self-complementarity (`butsonCode_isSelfComplementary`),
   strength `2` (`butsonCode_isStrengthTwo_of_prime`), Theorem 6 (`thm_Leducq6`) for prime
   `BH(n, q)` codes (and its extension to `q = 2`), and Theorem 2 for `F(C_q^m)` with `q` prime
   and `1 ≤ m` (plus counterexample for omitted `m = 0`).
4. **Ternary phase distance and bent bounds**: the phase-3 Hamming distance identity (`lemma_dh`,
   `lemma_dh_star_left`) and the `(2/3) n - (2/3) √n ≤ r(C_H) ≤ (2/3) n - (1/3) √n` covering
   radius bounds when `H ∈ BH(n, 3)` admits a bent vector.
-/

public section

namespace Papers.arxiv_2412_16579

open Matrix Complex

/-! ### 1. First-Order Reed--Muller Codes `R_q(1, m)` and Schmidt's Theorem -/

section ReedMuller

/-- Codeword length of `TauCeti.reedMullerCode (ZMod q) 1 m` is `q ^ m`. -/
theorem reedMuller_one_length (q m : ℕ) [NeZero q] :
    Fintype.card (Fin m → ZMod q) = q ^ m := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- For prime `q`, the first-order Reed--Muller code `R_q(1, m)` has cardinality `q ^ (m + 1)`.
-/
theorem reedMuller_one_ncard (q m : ℕ) [Fact q.Prime] :
    (TauCeti.reedMullerCode (ZMod q) 1 m : Set ((Fin m → ZMod q) → ZMod q)).ncard =
      q ^ (m + 1) := by
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [← Matrix.butsonCode_sylvesterGenMatrix_eq_reedMullerCode q m,
    Matrix.ncard_butsonCode_eq (Matrix.isButsonHadamard_sylvesterGenMatrix q m),
    reedMuller_one_length, pow_succ']

private lemma mem_reedMuller_one_iff {q m : ℕ} [Fact q.Prime]
    {c : (Fin m → ZMod q) → ZMod q} :
    c ∈ TauCeti.reedMullerCode (ZMod q) 1 m ↔
      ∃ (u : Fin m → ZMod q) (α : ZMod q), ∀ y, c y = (∑ i, u i * y i) + α := by
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [← SetLike.mem_coe, ← Matrix.butsonCode_sylvesterGenMatrix_eq_reedMullerCode q m,
    Matrix.mem_butsonCode]
  refine exists_congr fun u ↦ exists_congr fun α ↦ ?_
  have hrow : butsonLog q (sylvesterGenMatrix q m) u = fun y ↦ ∑ i, u i * y i := by
    ext y; rw [butsonLog_apply, sylvesterGenMatrix_apply, Complex.rootLog_stdAddChar]
  rw [hrow]; exact ⟨fun h y ↦ by rw [← h]; rfl, fun h ↦ funext fun y ↦ (h y).symm⟩

private lemma reedMuller_one_toAddSubgroup_ne_bot (q m : ℕ) [Fact q.Prime] :
    (TauCeti.reedMullerCode (ZMod q) 1 m).toAddSubgroup ≠ ⊥ := by
  intro hbot
  have h1 : Function.const (Fin m → ZMod q) (1 : ZMod q) ∈
      (TauCeti.reedMullerCode (ZMod q) 1 m).toAddSubgroup :=
    mem_reedMuller_one_iff.mpr ⟨(0 : Fin m → ZMod q), (1 : ZMod q), fun y ↦ by simp⟩
  rw [hbot, AddSubgroup.mem_bot] at h1
  exact one_ne_zero (congrFun h1 0)

private def splitCoordEquiv {q m : ℕ} (i : Fin m) :
    (Fin m → ZMod q) ≃ ZMod q × ({j : Fin m // j ≠ i} → ZMod q) where
  toFun y := (y i, fun j ↦ y j.1)
  invFun p k := if hk : k = i then p.1 else p.2 ⟨k, hk⟩
  left_inv y := funext fun k ↦ by by_cases hk : k = i <;> simp [hk]
  right_inv p := Prod.ext (by simp) (funext fun j ↦ by simp [j.2])

private lemma card_subtype_ne {m : ℕ} (i : Fin m) :
    Fintype.card {j : Fin m // j ≠ i} = m - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

private lemma hammingNorm_affine_eq_of_ne_zero {q m : ℕ} [Fact q.Prime]
    {u : Fin m → ZMod q} (hu : u ≠ 0) (α : ZMod q) :
    hammingNorm (fun y : Fin m → ZMod q ↦ (∑ j, u j * y j) + α) =
      (q - 1) * q ^ (m - 1) := by
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin m, u i ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  let e := splitCoordEquiv (q := q) i
  let g : ({j : Fin m // j ≠ i} → ZMod q) → ZMod q :=
    fun v ↦ -((∑ j : {j : Fin m // j ≠ i}, u j.1 * v j) + α) / u i
  have hsplit : ∀ (a : ZMod q) (v : {j : Fin m // j ≠ i} → ZMod q),
      (∑ j : Fin m, u j * e.symm (a, v) j) + α = 0 ↔ a = g v := fun a v ↦ by
    have hsum : (∑ j : Fin m, u j * e.symm (a, v) j) =
        u i * a + ∑ j : {j : Fin m // j ≠ i}, u j.1 * v j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp [e, splitCoordEquiv]
      · refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ by simpa using Subtype.ext_iff.mp h)
          (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj ↦ by simp [e, splitCoordEquiv, (Finset.mem_erase.mp hj).1])
    rw [hsum, add_assoc]
    constructor
    · intro hz
      have hmul : u i * a = -((∑ j : {j : Fin m // j ≠ i}, u j.1 * v j) + α) :=
        eq_neg_of_add_eq_zero_left hz
      exact (eq_div_iff hi).mpr (by rw [mul_comm]; exact hmul)
    · intro ha; rw [ha, mul_div_cancel₀ _ hi, neg_add_cancel]
  rw [hammingNorm, ← Finset.card_map e.toEmbedding]
  have hmap : (Finset.univ.filter fun y : Fin m → ZMod q ↦
        (∑ j, u j * y j) + α ≠ 0).map e.toEmbedding =
      Finset.univ.filter fun p : ZMod q × ({j : Fin m // j ≠ i} → ZMod q) ↦ p.1 ≠ g p.2 := by
    ext ⟨a, v⟩
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y, hy, hy_eq⟩
      have hsym : e.symm (a, v) = y := by rw [← hy_eq, Equiv.symm_apply_apply]
      rw [← hsym] at hy; exact mt (hsplit a v).mpr hy
    · intro hne
      exact ⟨e.symm (a, v), mt (hsplit a v).mp hne, Equiv.apply_symm_apply e (a, v)⟩
  rw [hmap]
  have hfib : (Finset.univ.filter fun p : ZMod q × ({j : Fin m // j ≠ i} → ZMod q) ↦
        p.1 ≠ g p.2).card =
      ∑ v : {j : Fin m // j ≠ i} → ZMod q,
        (Finset.univ.filter fun a : ZMod q ↦ a ≠ g v).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [Finset.card_filter]
  rw [hfib]
  have hinner (v : {j : Fin m // j ≠ i} → ZMod q) :
      (Finset.univ.filter fun a : ZMod q ↦ a ≠ g v).card = q - 1 := by
    rw [show (Finset.univ.filter fun a : ZMod q ↦ a ≠ g v) = Finset.univ.erase (g v) by
        ext a; simp [Finset.mem_erase],
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    card_subtype_ne i, smul_eq_mul, mul_comm]

/-- For `m = 0`, every nonzero codeword in `R_q(1, 0)` has weight `1`, so `hammingMinDist = 1`. -/
theorem reedMuller_one_hammingMinDist_zero (q : ℕ) [Fact q.Prime] :
    Set.hammingMinDist (TauCeti.reedMullerCode (ZMod q) 1 0 :
      Set ((Fin 0 → ZMod q) → ZMod q)) = 1 := by
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  have hle : Set.hammingMinDist
      (TauCeti.reedMullerCode (ZMod q) 1 0 : Set ((Fin 0 → ZMod q) → ZMod q)) ≤ 1 := by
    refine (Set.hammingMinDist_le_hammingNorm
      (x := Function.const (Fin 0 → ZMod q) (1 : ZMod q))
      (TauCeti.reedMullerCode (ZMod q) 1 0).zero_mem
      (mem_reedMuller_one_iff.mpr ⟨(0 : Fin 0 → ZMod q), (1 : ZMod q), fun _ ↦ by simp⟩)
      (fun h ↦ (one_ne_zero : (1 : ZMod q) ≠ 0) (congrFun h 0))).trans ?_
    exact (Finset.card_filter_le _ _).trans_eq
      (by rw [Finset.card_univ, reedMuller_one_length, pow_zero])
  have hge : 1 ≤ Set.hammingMinDist
      (TauCeti.reedMullerCode (ZMod q) 1 0 : Set ((Fin 0 → ZMod q) → ZMod q)) := by
    change 1 ≤ Set.hammingMinDist
      ((TauCeti.reedMullerCode (ZMod q) 1 0).toAddSubgroup : Set ((Fin 0 → ZMod q) → ZMod q))
    rw [Set.le_hammingMinDist_iff_hammingNorm (reedMuller_one_toAddSubgroup_ne_bot q 0)]
    intro c _ hc0
    exact Nat.pos_of_ne_zero (mt hammingNorm_eq_zero.mp hc0)
  exact le_antisymm hle hge

/-- True minimum Hamming distance of the first-order generalized Reed--Muller code `R_q(1, m)`
for prime `q` and `1 ≤ m`: `d(R_q(1, m)) = (q - 1) * q ^ (m - 1)`. -/
theorem reedMuller_one_hammingMinDist (q m : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    Set.hammingMinDist (TauCeti.reedMullerCode (ZMod q) 1 m :
      Set ((Fin m → ZMod q) → ZMod q)) = (q - 1) * q ^ (m - 1) := by
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  apply le_antisymm
  · let u : Fin m → ZMod q := Pi.single ⟨0, hm⟩ (1 : ZMod q)
    have hu : u ≠ 0 := fun h ↦
      (one_ne_zero : (1 : ZMod q) ≠ 0) (by simpa [u] using congrFun h ⟨0, hm⟩)
    let f : (Fin m → ZMod q) → ZMod q := fun y ↦ (∑ j, u j * y j) + 0
    have hf_mem : f ∈ TauCeti.reedMullerCode (ZMod q) 1 m :=
      mem_reedMuller_one_iff.mpr ⟨u, (0 : ZMod q), fun y ↦ rfl⟩
    have hf0 : f ≠ 0 := fun h ↦ by
      have h1 := congrFun h (fun _ ↦ (1 : ZMod q))
      simp [f, u] at h1
    exact (Set.hammingMinDist_le_hammingNorm
      (TauCeti.reedMullerCode (ZMod q) 1 m).zero_mem hf_mem hf0).trans_eq
      (hammingNorm_affine_eq_of_ne_zero hu 0)
  · change (q - 1) * q ^ (m - 1) ≤ Set.hammingMinDist
      ((TauCeti.reedMullerCode (ZMod q) 1 m).toAddSubgroup : Set ((Fin m → ZMod q) → ZMod q))
    rw [Set.le_hammingMinDist_iff_hammingNorm (reedMuller_one_toAddSubgroup_ne_bot q m)]
    intro c hc hc0
    obtain ⟨u, α, hcu⟩ := mem_reedMuller_one_iff.mp hc
    have hceq : c = fun y ↦ (∑ j, u j * y j) + α := funext hcu
    rw [hceq] at hc0 ⊢
    by_cases hu : u = 0
    · subst hu
      have hα : α ≠ 0 := fun h ↦ hc0 (funext fun y ↦ by simp [h])
      have hwt : hammingNorm (fun y : Fin m → ZMod q ↦
          (∑ j, (0 : Fin m → ZMod q) j * y j) + α) = q ^ m := by
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
        rw [hammingNorm, show (Finset.univ.filter fun _ : Fin m → ZMod q ↦ α ≠ 0) =
            Finset.univ by ext y; simp [hα], Finset.card_univ, reedMuller_one_length]
      rw [hwt]
      calc (q - 1) * q ^ (m - 1) ≤ q * q ^ (m - 1) :=
            Nat.mul_le_mul_right _ (Nat.sub_le q 1)
        _ = q ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
    · rw [hammingNorm_affine_eq_of_ne_zero hu α]

/-- Binary specialization (`q = 2`): `d(R_2(1, m)) = 2 ^ (m - 1)` for all `m : ℕ`. -/
theorem reedMuller_one_hammingMinDist_two (m : ℕ) :
    Set.hammingMinDist (TauCeti.reedMullerCode (ZMod 2) 1 m :
      Set ((Fin m → ZMod 2) → ZMod 2)) = 2 ^ (m - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [reedMuller_one_hammingMinDist_zero]
  · simpa using reedMuller_one_hammingMinDist 2 m hm

/-- For prime `q` and `1 ≤ m`, `(q - 1) * q ^ (m - 1) = q ^ (m - 1)` holds iff `q = 2`. -/
theorem reedMuller_one_hammingMinDist_eq_pow_iff (q m : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    Set.hammingMinDist (TauCeti.reedMullerCode (ZMod q) 1 m :
      Set ((Fin m → ZMod q) → ZMod q)) = q ^ (m - 1) ↔ q = 2 := by
  have hq : q.Prime := Fact.out
  rw [reedMuller_one_hammingMinDist q m hm]
  constructor
  · intro h
    have hpos : 0 < q ^ (m - 1) := pow_pos hq.pos _
    have h1 : q - 1 = 1 := Nat.eq_of_mul_eq_mul_right hpos (by simpa using h)
    omega
  · rintro rfl; simp

/-- Erratum counterexample for `main.tex:456`: `R_3(1, 1)` is a `(3, 9, 2)`-code, whereas the
paper's `q ^ (m - 1)` formula evaluates to `3 ^ (1 - 1) = 1 ≠ 2`. -/
theorem reedMuller_one_minDist_counterexample :
    Fintype.card (Fin 1 → ZMod 3) = 3 ∧
      (TauCeti.reedMullerCode (ZMod 3) 1 1 : Set ((Fin 1 → ZMod 3) → ZMod 3)).ncard = 9 ∧
      Set.hammingMinDist (TauCeti.reedMullerCode (ZMod 3) 1 1 :
        Set ((Fin 1 → ZMod 3) → ZMod 3)) = 2 ∧
      Set.hammingMinDist (TauCeti.reedMullerCode (ZMod 3) 1 1 :
        Set ((Fin 1 → ZMod 3) → ZMod 3)) ≠ 3 ^ (1 - 1) := by
  refine ⟨by rw [reedMuller_one_length]; norm_num, by rw [reedMuller_one_ncard]; norm_num,
    by simpa using reedMuller_one_hammingMinDist 3 1 le_rfl, ?_⟩
  rw [reedMuller_one_hammingMinDist 3 1 le_rfl]; decide

/-- For any prime `q`, the first-order Reed--Muller code `R_q(1, m)` has `ZMod q`-dimension
`m + 1`. -/
theorem reedMuller_one_finrank (q m : ℕ) [Fact q.Prime] :
    Module.finrank (ZMod q) (TauCeti.reedMullerCode (ZMod q) 1 m) = m + 1 := by
  classical
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  have hcard : Fintype.card (TauCeti.reedMullerCode (ZMod q) 1 m) = q ^ (m + 1) := by
    rw [← Nat.card_eq_fintype_card, ← SetLike.coe_sort_coe, Nat.card_coe_set_eq,
      reedMuller_one_ncard q m]
  have hpow : Fintype.card (TauCeti.reedMullerCode (ZMod q) 1 m) =
      q ^ Module.finrank (ZMod q) (TauCeti.reedMullerCode (ZMod q) 1 m) := by
    simpa [ZMod.card] using
      Module.card_eq_pow_finrank (K := ZMod q) (V := TauCeti.reedMullerCode (ZMod q) 1 m)
  exact Nat.pow_right_injective hq.two_le (hpow.symm.trans hcard)

/-- Parameter triple of `R_q(1, m)` for prime `q` and `1 ≤ m`: it is a
`(q ^ m, q ^ (m + 1), (q - 1) * q ^ (m - 1))`-code (`main.tex:456`, corrected). -/
theorem reedMuller_one_parameters (q m : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    Fintype.card (Fin m → ZMod q) = q ^ m ∧
      (TauCeti.reedMullerCode (ZMod q) 1 m : Set ((Fin m → ZMod q) → ZMod q)).ncard =
        q ^ (m + 1) ∧
      Set.hammingMinDist (TauCeti.reedMullerCode (ZMod q) 1 m :
        Set ((Fin m → ZMod q) → ZMod q)) = (q - 1) * q ^ (m - 1) :=
  ⟨reedMuller_one_length q m, reedMuller_one_ncard q m,
    reedMuller_one_hammingMinDist q m hm⟩

/-- The maximal nonlinearity `sup_f d(f, R_q(1, m))` equals the covering radius of `R_q(1, m)`.
-/
theorem max_nonlinearity_reedMuller_one_eq_coveringRadius (q m : ℕ) [Fact q.Prime] :
    sSup (Set.range fun f : (Fin m → ZMod q) → ZMod q ↦
      TauCeti.hammingDistInf f (TauCeti.reedMullerCode (ZMod q) 1 m :
        Set ((Fin m → ZMod q) → ZMod q))) =
      TauCeti.coveringRadius (TauCeti.reedMullerCode (ZMod q) 1 m :
        Set ((Fin m → ZMod q) → ZMod q)) := by
  classical
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  have hne : (TauCeti.reedMullerCode (ZMod q) 1 m :
      Set ((Fin m → ZMod q) → ZMod q)).Nonempty :=
    ⟨0, (TauCeti.reedMullerCode (ZMod q) 1 m).zero_mem⟩
  rw [TauCeti.coveringRadius_def, ite_eq_left_iff.mpr fun h ↦ absurd hne h]

/-- **Schmidt's theorem (2020) for `R_q(1, m)`** (`main.tex:458`): for prime `q`, `0 < m`, and
`Even m`, `ρ_q(m) = q ^ (m - 1) * (q - 1) - q ^ (m / 2 - 1)`. -/
theorem schmidt_coveringRadius_reedMuller_even {q m : ℕ} [Fact q.Prime] (hm : 0 < m)
    (heven : Even m) :
    TauCeti.coveringRadius (TauCeti.reedMullerCode (ZMod q) 1 m :
        Set ((Fin m → ZMod q) → ZMod q)) =
      q ^ (m - 1) * (q - 1) - q ^ (m / 2 - 1) := by
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨t, rfl⟩ := heven
  have ht : 0 < t := by omega
  have hbounds := Matrix.coveringRadius_butsonCode_sylvesterGenMatrix (q := q) (m := t + t) hq hm
  rw [Matrix.butsonCode_sylvesterGenMatrix_eq_reedMullerCode] at hbounds
  have hhalf : (t + t + 1) / 2 = t := by omega
  have hdiv : (t + t) / 2 = t := by omega
  have hsqrt : Real.sqrt ((q : ℝ) ^ (t + t)) = (q : ℝ) ^ t := by
    rw [show t + t = 2 * t by omega, mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
  rw [hhalf, hsqrt] at hbounds
  have hle_pow : q ^ (t - 1) ≤ q ^ (t + t - 1) * (q - 1) := by
    calc q ^ (t - 1) ≤ q ^ (t + t - 1) := Nat.pow_le_pow_right hq.one_le (by omega)
      _ ≤ q ^ (t + t - 1) * (q - 1) := Nat.le_mul_of_pos_right _ (by have := hq.two_le; omega)
  have hcast : ((q ^ (t + t - 1) * (q - 1) - q ^ (t - 1) : ℕ) : ℝ) =
      ((q - 1 : ℝ) / q) * (q : ℝ) ^ (t + t) - (1 / (q : ℝ)) * (q : ℝ) ^ t := by
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hqm : (q : ℝ) ^ (t + t) = (q : ℝ) ^ (t + t - 1) * q := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    have hqt : (q : ℝ) ^ t = (q : ℝ) ^ (t - 1) * q := by
      conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ]
    rw [Nat.cast_sub hle_pow, Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_one, hqm, hqt]
    field_simp
  rw [← hcast] at hbounds
  have hcr : (TauCeti.coveringRadius (TauCeti.reedMullerCode (ZMod q) 1 (t + t) :
        Set ((Fin (t + t) → ZMod q) → ZMod q)) : ℝ) =
      ((q ^ (t + t - 1) * (q - 1) - q ^ (t - 1) : ℕ) : ℝ) :=
    le_antisymm hbounds.2 hbounds.1
  rw [hdiv]
  exact Nat.cast_injective hcr

/-- Real-valued form of Schmidt's formula for prime `q`, `0 < m`, `Even m`. -/
theorem schmidt_coveringRadius_reedMuller_even_real {q m : ℕ} [Fact q.Prime] (hm : 0 < m)
    (heven : Even m) :
    (TauCeti.coveringRadius (TauCeti.reedMullerCode (ZMod q) 1 m :
        Set ((Fin m → ZMod q) → ZMod q)) : ℝ) =
      ((q - 1 : ℝ) / q) * (q ^ m : ℝ) - (1 / (q : ℝ)) * (q : ℝ) ^ (m / 2) := by
  have hq : q.Prime := Fact.out
  obtain ⟨t, rfl⟩ := heven
  have ht : 0 < t := by omega
  rw [schmidt_coveringRadius_reedMuller_even hm ⟨t, rfl⟩]
  have hdiv : (t + t) / 2 = t := by omega
  have hle_pow : q ^ (t - 1) ≤ q ^ (t + t - 1) * (q - 1) :=
    (Nat.pow_le_pow_right hq.one_le (by omega)).trans
      (Nat.le_mul_of_pos_right _ (by have := hq.two_le; omega))
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hqm : (q : ℝ) ^ (t + t) = (q : ℝ) ^ (t + t - 1) * q := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  have hqt : (q : ℝ) ^ t = (q : ℝ) ^ (t - 1) * q := by
    conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ]
  rw [hdiv, Nat.cast_sub hle_pow, Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_one, hqm, hqt]
  field_simp

/-- Boundary counterexample for `main.tex:458`: when `m = 0` and `q = 3`, `Even 0` and
`Nat.Prime 3` hold, yet `ρ_3(0) = 0` whereas Schmidt's formula evaluates to `1` in `ℕ` and `1/3`
in `ℝ`. -/
theorem schmidt_m_zero_counterexample :
    Even 0 ∧ Nat.Prime 3 ∧
      TauCeti.coveringRadius (TauCeti.reedMullerCode (ZMod 3) 1 0 :
        Set ((Fin 0 → ZMod 3) → ZMod 3)) = 0 ∧
      3 ^ (0 - 1) * (3 - 1) - 3 ^ (0 / 2 - 1) = 1 ∧
      (3 : ℝ) ^ ((0 : ℤ) - 1) * (3 - 1 : ℝ) - (3 : ℝ) ^ ((0 / 2 : ℤ) - 1) = 1 / 3 := by
  have htop : TauCeti.reedMullerCode (ZMod 3) 1 0 = ⊤ :=
    TauCeti.reedMullerCode_eq_top_of_le (ZMod 3) (by simp)
  have hcov : TauCeti.coveringRadius (TauCeti.reedMullerCode (ZMod 3) 1 0 :
      Set ((Fin 0 → ZMod 3) → ZMod 3)) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [TauCeti.coveringRadius_le_iff ⟨0, (TauCeti.reedMullerCode (ZMod 3) 1 0).zero_mem⟩]
    intro y
    exact ⟨y, by rw [htop]; trivial, TauCeti.self_mem_hammingBall y 0⟩
  refine ⟨⟨0, rfl⟩, by decide, hcov, by decide, by norm_num⟩

end ReedMuller

/-! ### 2. Butson Codes `R_H`, `C_H`, and the `BH(4, 8)` Example -/

section FormaLogExample

/-- Explicit row code `R_H` of `formaLogMatrix ∈ BH(4, 8)` (`main.tex:466`). -/
theorem formaLogMatrix_rowCode_eq :
    Matrix.butsonRowCode 8 formaLogMatrix =
      {![0, 0, 0, 0], ![0, 2, 4, 6], ![0, 4, 0, 4], ![0, 6, 4, 2]} := by
  ext v
  rw [Matrix.mem_butsonRowCode]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left; ext j; fin_cases j <;> simp
    · right; left; ext j; fin_cases j <;> simp
    · right; right; left; ext j; fin_cases j <;> simp
    · right; right; right; ext j; fin_cases j <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by ext j; fin_cases j <;> simp⟩
    · exact ⟨1, by ext j; fin_cases j <;> simp⟩
    · exact ⟨2, by ext j; fin_cases j <;> simp⟩
    · exact ⟨3, by ext j; fin_cases j <;> simp⟩

/-- The row code `R_H` of `formaLogMatrix` has cardinality `4`. -/
theorem formaLogMatrix_rowCode_ncard :
    (Matrix.butsonRowCode 8 formaLogMatrix).ncard = 4 := by
  rw [formaLogMatrix_rowCode_eq, Set.ncard_insert_of_notMem (by decide),
    Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
    Set.ncard_singleton]

/-- Explicit enumeration of the `32` codewords of `C_H` for `formaLogMatrix` (`main.tex:467`).
-/
theorem formaLogMatrix_butsonCode_eq :
    Matrix.butsonCode 8 formaLogMatrix =
      ⋃ i : ZMod 8,
        {![i, i, i, i], ![i, 2 + i, 4 + i, 6 + i],
          ![i, 4 + i, i, 4 + i], ![i, 6 + i, 4 + i, 2 + i]} := by
  ext v
  rw [Matrix.butsonCode_def, Set.mem_ofPred_eq, formaLogMatrix_rowCode_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨r, hr, i, rfl⟩
    refine ⟨i, ?_⟩
    rcases hr with rfl | rfl | rfl | rfl
    · left; ext j; fin_cases j <;> simp
    · right; left; ext j; fin_cases j <;> simp
    · right; right; left; ext j; fin_cases j <;> simp
    · right; right; right; ext j; fin_cases j <;> simp
  · rintro ⟨i, hi⟩
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨![0, 0, 0, 0], Or.inl rfl, i, by ext j; fin_cases j <;> simp⟩
    · exact ⟨![0, 2, 4, 6], Or.inr (Or.inl rfl), i, by ext j; fin_cases j <;> simp⟩
    · exact ⟨![0, 4, 0, 4], Or.inr (Or.inr (Or.inl rfl)), i, by ext j; fin_cases j <;> simp⟩
    · exact ⟨![0, 6, 4, 2], Or.inr (Or.inr (Or.inr rfl)), i, by ext j; fin_cases j <;> simp⟩

/-- The Butson code `C_H` of `formaLogMatrix` has cardinality `32`. -/
theorem formaLogMatrix_butsonCode_ncard :
    (Matrix.butsonCode 8 formaLogMatrix).ncard = 32 := by
  rw [Matrix.ncard_butsonCode_eq isButsonHadamard_formaLogMatrix, Fintype.card_fin]

private lemma two_mul_hammingDist_butsonCode_ge_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {H : Matrix ι ι ℂ} (hH : H.IsButsonHadamard k) {c₁ c₂ : ι → ZMod k}
    (hc₁ : c₁ ∈ Matrix.butsonCode k H) (hc₂ : c₂ ∈ Matrix.butsonCode k H) (hne : c₁ ≠ c₂) :
    Fintype.card ι ≤ 2 * hammingDist c₁ c₂ := by
  have : NeZero k := hH.neZero_phase
  obtain ⟨i₁, α₁, rfl⟩ := Matrix.mem_butsonCode.mp hc₁
  obtain ⟨i₂, α₂, rfl⟩ := Matrix.mem_butsonCode.mp hc₂
  by_cases hi : i₁ = i₂
  · subst hi
    have hα : α₁ ≠ α₂ := fun h ↦ hne (by rw [h])
    have hall : hammingDist (butsonLog k H i₁ + Function.const ι α₁)
        (butsonLog k H i₁ + Function.const ι α₂) = Fintype.card ι := by
      rw [hammingDist, show (Finset.univ.filter fun j : ι ↦
          (butsonLog k H i₁ + Function.const ι α₁) j ≠
            (butsonLog k H i₁ + Function.const ι α₂) j) = Finset.univ by
        ext j; simp [hα], Finset.card_univ]
    rw [hall]; omega
  · let S : Finset ι := Finset.univ.filter fun j : ι ↦
      (butsonLog k H i₁ + Function.const ι α₁) j = (butsonLog k H i₂ + Function.const ι α₂) j
    let u : ℂ := ZMod.stdAddChar (α₂ - α₁)
    have hagree : ∀ j ∈ S, H i₁ j * star (H i₂ j) = u := fun j hj ↦ by
      have hlog : butsonLog k H i₁ j + α₁ = butsonLog k H i₂ j + α₂ := by
        simpa [S] using (Finset.mem_filter.mp hj).2
      have hchar := congrArg (ZMod.stdAddChar (N := k)) hlog
      simp only [butsonLog_apply, AddChar.map_add_eq_mul,
        Complex.stdAddChar_rootLog (hH.pow_eq_one i₁ j),
        Complex.stdAddChar_rootLog (hH.pow_eq_one i₂ j)] at hchar
      have h2star : H i₂ j * star (H i₂ j) = 1 := by
        have hne2 : H i₂ j ≠ 0 := fun h ↦ by
          have hp := hH.pow_eq_one i₂ j; rw [h, zero_pow hH.k_pos.ne'] at hp; exact zero_ne_one hp
        rw [Complex.star_eq_inv_of_pow_eq_one hH.k_pos.ne' (hH.pow_eq_one i₂ j),
          mul_inv_cancel₀ hne2]
      have h1star : ZMod.stdAddChar α₁ * star (ZMod.stdAddChar α₁) = 1 := by
        have hne1 : (ZMod.stdAddChar α₁ : ℂ) ≠ 0 := (ZMod.stdAddChar.val_isUnit α₁).ne_zero
        rw [Complex.star_eq_inv_of_pow_eq_one hH.k_pos.ne'
            ((Complex.pow_eq_one_iff_exists_zmod k).mpr ⟨α₁, rfl⟩), mul_inv_cancel₀ hne1]
      calc H i₁ j * star (H i₂ j)
          = (H i₁ j * ZMod.stdAddChar α₁) * star (ZMod.stdAddChar α₁) * star (H i₂ j) := by
            rw [mul_assoc (H i₁ j), h1star, mul_one]
        _ = (H i₂ j * ZMod.stdAddChar α₂) * star (ZMod.stdAddChar α₁) * star (H i₂ j) := by
            rw [hchar]
        _ = (H i₂ j * star (H i₂ j)) * (ZMod.stdAddChar α₂ * star (ZMod.stdAddChar α₁)) := by ring
        _ = u := by
            dsimp only [u]
            rw [h2star, one_mul, sub_eq_add_neg, AddChar.map_add_eq_mul,
              AddChar.map_neg_eq_inv,
              Complex.star_eq_inv_of_pow_eq_one hH.k_pos.ne'
                ((Complex.pow_eq_one_iff_exists_zmod k).mpr ⟨α₁, rfl⟩)]
    have horth : ∑ j : ι, H i₁ j * star (H i₂ j) = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hi] using
        congrFun (congrFun hH.isHadamard.mul_conjTranspose i₁) i₂
    have hsplit : (S.card : ℂ) * u = - ∑ j ∈ Finset.univ \ S, H i₁ j * star (H i₂ j) := by
      have hadd := Finset.sum_sdiff (s₁ := S) (s₂ := (Finset.univ : Finset ι))
        (Finset.subset_univ S) (f := fun j ↦ H i₁ j * star (H i₂ j))
      rw [horth, Finset.sum_congr rfl hagree, Finset.sum_const, nsmul_eq_mul] at hadd
      exact eq_neg_of_add_eq_zero_right hadd
    have hnorm_lhs : ‖(S.card : ℂ) * u‖ = (S.card : ℝ) := by
      rw [norm_mul, Complex.norm_natCast, show ‖u‖ = 1 from AddChar.norm_apply _ _, mul_one]
    have hnorm_rhs : ‖- ∑ j ∈ Finset.univ \ S, H i₁ j * star (H i₂ j)‖ ≤
        ((Finset.univ \ S).card : ℝ) := by
      rw [norm_neg]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j ∈ Finset.univ \ S, ‖H i₁ j * star (H i₂ j)‖ = 1 := fun j _ ↦ by
        rw [norm_mul, norm_star,
          Complex.norm_eq_one_of_pow_eq_one (hH.pow_eq_one i₁ j) hH.k_pos.ne',
          Complex.norm_eq_one_of_pow_eq_one (hH.pow_eq_one i₂ j) hH.k_pos.ne', mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hS_le : (S.card : ℝ) ≤ ((Finset.univ \ S).card : ℝ) := by
      rw [← hnorm_lhs, hsplit]; exact hnorm_rhs
    have hS_nat : S.card ≤ (Finset.univ \ S).card := by exact_mod_cast hS_le
    have hdist_eq : (Finset.univ \ S).card =
        hammingDist (butsonLog k H i₁ + Function.const ι α₁)
          (butsonLog k H i₂ + Function.const ι α₂) := by
      rw [hammingDist]; congr 1; ext j; simp [S]
    have hsum_card : S.card + (Finset.univ \ S).card = Fintype.card ι := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      have : S.card ≤ Fintype.card ι := Finset.card_le_univ S
      omega
    omega

/-- The Butson code `C_H` of `formaLogMatrix ∈ BH(4, 8)` is a `(4, 32, 2)`-code (`main.tex:468`).
-/
theorem formaLogMatrix_butsonCode_hammingMinDist :
    Set.hammingMinDist (Matrix.butsonCode 8 formaLogMatrix) = 2 := by
  apply le_antisymm
  · have h0 : ![0, 0, 0, 0] ∈ Matrix.butsonCode 8 formaLogMatrix := by
      rw [formaLogMatrix_butsonCode_eq, Set.mem_iUnion]
      exact ⟨0, Or.inl rfl⟩
    have h2 : ![0, 4, 0, 4] ∈ Matrix.butsonCode 8 formaLogMatrix := by
      rw [formaLogMatrix_butsonCode_eq, Set.mem_iUnion]
      exact ⟨0, Or.inr (Or.inr (Or.inl (by ext j; fin_cases j <;> simp)))⟩
    have hne : (![0, 0, 0, 0] : Fin 4 → ZMod 8) ≠ ![0, 4, 0, 4] := by decide
    have hdist : hammingDist (![0, 0, 0, 0] : Fin 4 → ZMod 8) ![0, 4, 0, 4] = 2 := by decide
    exact (Set.hammingMinDist_le h0 h2 hne).trans_eq hdist
  · have hnt : (Matrix.butsonCode 8 formaLogMatrix).Nontrivial := by
      refine ⟨![0, 0, 0, 0], ?_, ![0, 4, 0, 4], ?_, by decide⟩ <;>
        rw [formaLogMatrix_butsonCode_eq, Set.mem_iUnion]
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨0, Or.inr (Or.inr (Or.inl (by ext j; fin_cases j <;> simp)))⟩
    rw [Set.le_hammingMinDist_iff hnt]
    intro c₁ hc₁ c₂ hc₂ hne
    have h2 := two_mul_hammingDist_butsonCode_ge_card isButsonHadamard_formaLogMatrix hc₁ hc₂ hne
    rw [Fintype.card_fin] at h2
    omega

end FormaLogExample

/-! ### 3. Leducq's Covering Radius Bounds (Theorems 6 and 2) -/

section LeducqBounds

/-- Every Butson code `C_H` is self-complementary (`main.tex:480`). -/
theorem butsonCode_isSelfComplementary {m n : Type*} (k : ℕ) (H : Matrix m n ℂ) :
    Set.IsSelfComplementaryCode (Matrix.butsonCode k H) :=
  Matrix.isSelfComplementaryCode_butsonCode k H

/-- For prime `q` and `H ∈ BH(n, q)` (`n` nonempty), `C_H` has strength `2` (`main.tex:482`).
-/
theorem butsonCode_isStrengthTwo_of_prime {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {q : ℕ} [NeZero q] (hq : q.Prime) {H : Matrix ι ι ℂ} (hH : H.IsButsonHadamard q) :
    Set.IsStrengthTwoCode (Matrix.butsonCode q H) :=
  Matrix.isStrengthTwoCode_butsonCode_of_prime hq hH

/-- **Theorem `\ref{Leducq6}`** (`main.tex:473-477`), generalized to all primes `q` (including
`q = 2`): for `H ∈ BH(n, q)` with `n` nonempty, `r(C_H) ≤ ((q - 1) / q) * n - (1 / q) * √n`. -/
theorem thm_Leducq6 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {q : ℕ} [NeZero q] (hq : q.Prime) {H : Matrix ι ι ℂ} (hH : H.IsButsonHadamard q) :
    (TauCeti.coveringRadius (Matrix.butsonCode q H) : ℝ) ≤
      ((q - 1 : ℝ) / q) * Fintype.card ι - (1 / (q : ℝ)) * Real.sqrt (Fintype.card ι) :=
  Matrix.coveringRadius_butsonCode_le hq hH

/-- Non-degenerate joint-hypothesis witness for `thm_Leducq6`: for `q = 3` and `n = 9`
(`Fin 2 → ZMod 3`), `sylvesterGenMatrix 3 2` is a `BH(9, 3)` matrix of prime phase `3`. -/
theorem thm_Leducq6_witness :
    ∃ H : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ,
      2 ≤ Fintype.card (Fin 2 → ZMod 3) ∧ Nat.Prime 3 ∧ H.IsButsonHadamard 3 := by
  refine ⟨sylvesterGenMatrix 3 2, ?_, by decide, isButsonHadamard_sylvesterGenMatrix 3 2⟩
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  decide

/-- Repaired **Theorem 2 of Leducq** (`main.tex:487-490`): for prime `q` and `1 ≤ m`,
`((q - 1)/q) * q^m - (1/q) * q^((m + 1)/2) ≤ r(C_H) ≤ ((q - 1)/q) * q^m - (1/q) * √(q^m)`
where `H = sylvesterGenMatrix q m`. -/
theorem thm_Leducq2 {q m : ℕ} [NeZero q] (hq : q.Prime) (hm : 1 ≤ m) :
    ((q - 1 : ℝ) / q) * (q ^ m : ℝ) - (1 / (q : ℝ)) * (q : ℝ) ^ ((m + 1) / 2 : ℕ) ≤
        (TauCeti.coveringRadius (Matrix.butsonCode q (Matrix.sylvesterGenMatrix q m)) : ℝ) ∧
      (TauCeti.coveringRadius (Matrix.butsonCode q (Matrix.sylvesterGenMatrix q m)) : ℝ) ≤
        ((q - 1 : ℝ) / q) * (q ^ m : ℝ) - (1 / (q : ℝ)) * Real.sqrt (q ^ m : ℝ) :=
  Matrix.coveringRadius_butsonCode_sylvesterGenMatrix hq hm

private lemma nat_ceil_half_eq (m : ℕ) : Nat.ceil ((m : ℝ) / 2) = (m + 1) / 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hpos : (m + 1) / 2 ≠ 0 := by omega
    rw [Nat.ceil_eq_iff hpos]
    constructor
    · have h1 : (((m + 1) / 2 - 1 : ℕ) : ℝ) * 2 < (m : ℝ) := by
        exact_mod_cast (by omega : ((m + 1) / 2 - 1) * 2 < m)
      linarith
    · have h2 : (m : ℝ) ≤ (((m + 1) / 2 : ℕ) : ℝ) * 2 := by
        exact_mod_cast (by omega : m ≤ ((m + 1) / 2) * 2)
      linarith

/-- Real-exponent form of Leducq's Theorem 2 matching `q ^ ⌈m/2⌉` and `q ^ (m/2)`. -/
theorem thm_Leducq2_rpow {q m : ℕ} [NeZero q] (hq : q.Prime) (hm : 1 ≤ m) :
    ((q - 1 : ℝ) / q) * (q ^ m : ℝ) - (1 / (q : ℝ)) * (q : ℝ) ^ Nat.ceil ((m : ℝ) / 2) ≤
        (TauCeti.coveringRadius (Matrix.butsonCode q (Matrix.sylvesterGenMatrix q m)) : ℝ) ∧
      (TauCeti.coveringRadius (Matrix.butsonCode q (Matrix.sylvesterGenMatrix q m)) : ℝ) ≤
        ((q - 1 : ℝ) / q) * (q ^ m : ℝ) - (1 / (q : ℝ)) * (q : ℝ) ^ ((m : ℝ) / 2) := by
  have h := thm_Leducq2 hq hm
  have hsqrt : Real.sqrt (q ^ m : ℝ) = (q : ℝ) ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (q : ℝ) m, ← Real.rpow_mul (Nat.cast_nonneg q)]
    congr 1; ring
  rwa [nat_ceil_half_eq m, ← hsqrt]

/-- For any ordering `e : (Fin m → ZMod q) ≃ AddChar (Fin m → ZMod q) ℂ` of the character
table `F(C_q^m)`, its Butson row code coincides with that of `sylvesterGenMatrix q m`. -/
theorem butsonRowCode_abelianCharMatrixOn_eq_sylvesterGenMatrix (q m : ℕ) [NeZero q]
    (e : (Fin m → ZMod q) ≃ AddChar (Fin m → ZMod q) ℂ) :
    Matrix.butsonRowCode q (Matrix.abelianCharMatrixOn e) =
      Matrix.butsonRowCode q (Matrix.sylvesterGenMatrix q m) := by
  let φ : (Fin m → ZMod q) → AddChar (Fin m → ZMod q) ℂ := fun u ↦
    { toFun := fun g ↦ ZMod.stdAddChar (∑ i : Fin m, u i * g i)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun g₁ g₂ ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul] }
  have hφ_inj : Function.Injective φ := fun u₁ u₂ hu ↦ funext fun i ↦ by
    have heval : φ u₁ (Pi.single i 1) = φ u₂ (Pi.single i 1) :=
      congrArg (fun χ ↦ χ (Pi.single i 1)) hu
    have hs : ZMod.stdAddChar (u₁ i) = ZMod.stdAddChar (u₂ i) := by
      simpa [φ, Pi.single_apply] using heval
    exact ZMod.injective_stdAddChar hs
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, (AddChar.card_eq).symm⟩
  ext v
  simp only [Matrix.mem_butsonRowCode]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨u, hu⟩ := hφ_bij.surjective (e i)
    refine ⟨u, ?_⟩
    ext g
    simp only [butsonLog_apply, sylvesterGenMatrix_apply, abelianCharMatrixOn_apply]
    exact congrArg (Complex.rootLog q) (congrArg (fun χ ↦ χ g) hu)
  · rintro ⟨u, rfl⟩
    refine ⟨e.symm (φ u), ?_⟩
    ext g
    simp only [butsonLog_apply, sylvesterGenMatrix_apply, abelianCharMatrixOn_apply,
      e.apply_symm_apply]
    rfl

/-- For any ordering `e : (Fin m → ZMod q) ≃ AddChar (Fin m → ZMod q) ℂ`, `F(C_q^m)` yields the
same Butson code `C_H` as `sylvesterGenMatrix q m`. -/
theorem butsonCode_abelianCharMatrixOn_eq_sylvesterGenMatrix (q m : ℕ) [NeZero q]
    (e : (Fin m → ZMod q) ≃ AddChar (Fin m → ZMod q) ℂ) :
    Matrix.butsonCode q (Matrix.abelianCharMatrixOn e) =
      Matrix.butsonCode q (Matrix.sylvesterGenMatrix q m) := by
  ext v
  simp only [Matrix.butsonCode_def, Set.mem_ofPred_eq,
    butsonRowCode_abelianCharMatrixOn_eq_sylvesterGenMatrix q m e]

/-- Leducq's Theorem 2 (`main.tex:487-490`) stated for any character-table ordering
`H = abelianCharMatrixOn e` of `C_q^m` (`q` prime, `1 ≤ m`). -/
theorem thm_Leducq2_abelianCharMatrix {q m : ℕ} [NeZero q] (hq : q.Prime) (hm : 1 ≤ m)
    (e : (Fin m → ZMod q) ≃ AddChar (Fin m → ZMod q) ℂ) :
    ((q - 1 : ℝ) / q) * (q ^ m : ℝ) - (1 / (q : ℝ)) * (q : ℝ) ^ ((m + 1) / 2 : ℕ) ≤
        (TauCeti.coveringRadius (Matrix.butsonCode q (Matrix.abelianCharMatrixOn e)) : ℝ) ∧
      (TauCeti.coveringRadius (Matrix.butsonCode q (Matrix.abelianCharMatrixOn e)) : ℝ) ≤
        ((q - 1 : ℝ) / q) * (q ^ m : ℝ) - (1 / (q : ℝ)) * Real.sqrt (q ^ m : ℝ) := by
  rw [butsonCode_abelianCharMatrixOn_eq_sylvesterGenMatrix q m e]
  exact thm_Leducq2 hq hm

/-- The canonical character table `F(C_q^m)` has the same Butson row code as
`sylvesterGenMatrix q m`. -/
theorem butsonRowCode_abelianCharMatrix_eq_sylvesterGenMatrix (q m : ℕ) [NeZero q] :
    Matrix.butsonRowCode q (Matrix.abelianCharMatrix (Fin m → ZMod q)) =
      Matrix.butsonRowCode q (Matrix.sylvesterGenMatrix q m) := by
  let e : (Fin m → ZMod q) ≃ AddChar (Fin m → ZMod q) ℂ :=
    Fintype.equivOfCardEq (AddChar.card_eq (α := Fin m → ZMod q)).symm
  rw [← butsonRowCode_abelianCharMatrixOn_eq_sylvesterGenMatrix q m e]
  ext v
  simp only [Matrix.mem_butsonRowCode]
  refine ⟨fun ⟨χ, h⟩ ↦ ⟨e.symm χ, ?_⟩, fun ⟨i, h⟩ ↦ ⟨e i, ?_⟩⟩ <;>
    ext g <;> have hg := congrFun h g <;>
    simpa only [butsonLog_apply, abelianCharMatrix_apply, abelianCharMatrixOn_apply,
      e.apply_symm_apply] using hg

/-- The canonical character table `F(C_q^m)` generates the same Butson code `C_H` as
`sylvesterGenMatrix q m`. -/
theorem butsonCode_abelianCharMatrix_eq_sylvesterGenMatrix (q m : ℕ) [NeZero q] :
    Matrix.butsonCode q (Matrix.abelianCharMatrix (Fin m → ZMod q)) =
      Matrix.butsonCode q (Matrix.sylvesterGenMatrix q m) := by
  ext v
  simp only [Matrix.butsonCode_def, Set.mem_ofPred_eq,
    butsonRowCode_abelianCharMatrix_eq_sylvesterGenMatrix q m]

/-- Leducq's Theorem 2 stated for the canonical character table `F(C_q^m)` (`q` prime,
`1 ≤ m`). -/
theorem thm_Leducq2_abelianCharMatrix_canonical {q m : ℕ} [NeZero q] (hq : q.Prime)
    (hm : 1 ≤ m) :
    ((q - 1 : ℝ) / q) * (q ^ m : ℝ) - (1 / (q : ℝ)) * (q : ℝ) ^ ((m + 1) / 2 : ℕ) ≤
        (TauCeti.coveringRadius
          (Matrix.butsonCode q (Matrix.abelianCharMatrix (Fin m → ZMod q))) : ℝ) ∧
      (TauCeti.coveringRadius
          (Matrix.butsonCode q (Matrix.abelianCharMatrix (Fin m → ZMod q))) : ℝ) ≤
        ((q - 1 : ℝ) / q) * (q ^ m : ℝ) - (1 / (q : ℝ)) * Real.sqrt (q ^ m : ℝ) := by
  rw [butsonCode_abelianCharMatrix_eq_sylvesterGenMatrix q m]
  exact thm_Leducq2 hq hm

/-- Erratum counterexample for `main.tex:487-490` (omitted `m ≥ 1`): at `q = 3, m = 0`, the
covering radius is `0` whereas the lower bound evaluates to `1 / 3 > 0`. -/
theorem leducq_thm2_m_zero_counterexample :
    Nat.Prime 3 ∧
      TauCeti.coveringRadius (Matrix.butsonCode 3 (Matrix.sylvesterGenMatrix 3 0)) = 0 ∧
      (TauCeti.coveringRadius (Matrix.butsonCode 3 (Matrix.sylvesterGenMatrix 3 0)) : ℝ) <
        ((3 - 1 : ℝ) / 3) * (3 ^ 0 : ℝ) - (1 / (3 : ℝ)) * (3 : ℝ) ^ ((0 + 1) / 2 : ℕ) := by
  have hcov :
      TauCeti.coveringRadius (Matrix.butsonCode 3 (Matrix.sylvesterGenMatrix 3 0)) = 0 := by
    rw [Matrix.butsonCode_sylvesterGenMatrix_eq_reedMullerCode]
    have htop : TauCeti.reedMullerCode (ZMod 3) 1 0 = ⊤ :=
      TauCeti.reedMullerCode_eq_top_of_le (ZMod 3) (by simp)
    apply Nat.eq_zero_of_le_zero
    rw [TauCeti.coveringRadius_le_iff ⟨0, (TauCeti.reedMullerCode (ZMod 3) 1 0).zero_mem⟩]
    intro y
    exact ⟨y, by rw [htop]; trivial, TauCeti.self_mem_hammingBall y 0⟩
  refine ⟨by decide, hcov, ?_⟩
  rw [hcov]; norm_num

end LeducqBounds

/-! ### 4. Phase-3 Hamming Distance Lemma and Bent Covering Radius Bounds -/

section TernaryBentBounds

/-- **Lemma `\ref{lemma-dh}`** (`main.tex:494-503`): for cube-root-of-unity vectors
`v, w : ι → ℂ`, `d(L(v), L(w)) = (2/3) * (|ι| - Re(v ⬝ᵥ star w))`. -/
theorem lemma_dh {ι : Type*} [Fintype ι] {v w : ι → ℂ}
    (hv : ∀ i, v i ^ 3 = 1) (hw : ∀ i, w i ^ 3 = 1) :
    (hammingDist (Complex.vecRootLog 3 v) (Complex.vecRootLog 3 w) : ℝ) =
      (2 / 3 : ℝ) * (Fintype.card ι - (v ⬝ᵥ star w).re) :=
  Complex.hammingDist_vecRootLog_three hv hw

/-- Conjugate-left form of Lemma `\ref{lemma-dh}`:
`d(L(v), L(w)) = (2/3) * (|ι| - Re(star v ⬝ᵥ w))`. -/
theorem lemma_dh_star_left {ι : Type*} [Fintype ι] {v w : ι → ℂ}
    (hv : ∀ i, v i ^ 3 = 1) (hw : ∀ i, w i ^ 3 = 1) :
    (hammingDist (Complex.vecRootLog 3 v) (Complex.vecRootLog 3 w) : ℝ) =
      (2 / 3 : ℝ) * (Fintype.card ι - (star v ⬝ᵥ w).re) :=
  Complex.hammingDist_vecRootLog_three_star_left hv hw

/-- **Ternary bent covering radius theorem** (`main.tex:505-515`): if `H ∈ BH(n, 3)` admits a
bent vector `x`, then `(2/3) * n - (2/3) * √n ≤ r(C_H) ≤ (2/3) * n - (1/3) * √n`. -/
theorem coveringRadius_butsonCode_three_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {x : ι → ℂ} (hx : IsBent 3 H x) :
    (2 / 3 : ℝ) * Fintype.card ι - (2 / 3 : ℝ) * Real.sqrt (Fintype.card ι) ≤
        (TauCeti.coveringRadius (Matrix.butsonCode 3 H) : ℝ) ∧
      (TauCeti.coveringRadius (Matrix.butsonCode 3 H) : ℝ) ≤
        (2 / 3 : ℝ) * Fintype.card ι - (1 / 3 : ℝ) * Real.sqrt (Fintype.card ι) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hcard : Fintype.card ι = 0 := Fintype.card_eq_zero
    have hcov : TauCeti.coveringRadius (Matrix.butsonCode 3 H) = 0 :=
      Nat.eq_zero_of_le_zero ((TauCeti.coveringRadius_le_card _).trans_eq hcard)
    simp [hcov]
  · exact Matrix.coveringRadius_butsonCode_three_bounds (isBent_iff.mp hx)

/-- Non-vacuous witness for `coveringRadius_butsonCode_three_bounds`: `sylvesterGenMatrix 3 2`
is a `9 × 9` ternary Butson Hadamard matrix admitting the bent vector `kswBentVector 3 1`. -/
theorem coveringRadius_butsonCode_three_bounds_witness :
    ∃ (H : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) (x : (Fin 2 → ZMod 3) → ℂ),
      2 ≤ Fintype.card (Fin 2 → ZMod 3) ∧ IsBent 3 H x := by
  refine ⟨sylvesterGenMatrix 3 2, kswBentVector 3 1, ?_,
    isBent_iff.mpr (ex_sd_bent 3 1).isBent⟩
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  decide

end TernaryBentBounds

end Papers.arxiv_2412_16579
