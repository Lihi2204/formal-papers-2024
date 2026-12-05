module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Somphong Jitman, "Characterizations and Constructions of Linear Intersection Pairs of Cyclic
Codes over Finite Fields", arXiv:2401.02077 (v1, 2024), https://arxiv.org/abs/2401.02077v1.
Original paper copyright (c) 2024 Somphong Jitman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.ResidualGriesmer
public import PaperLib.InformationTheory.Coding.SpherePacking

/-!
# Distance-Optimality of Binary Linear Code Parameters in Section 4

Formalization of the minimum-distance optimality property (`IsOptimalBinaryLinearCode n k d`) for
the 20 distinct `[n, k, d]_2` parameter triples appearing in Tables 1–3 of Section 4 of Somphong
Jitman, *"Characterizations and Constructions of Linear Intersection Pairs of Cyclic Codes over
Finite Fields"* (`arXiv:2401.02077v1`), proved under standard Lean axioms via the Griesmer,
sphere-packing, puncturing, parity-check extension, and residual-code bounds.

## Main declarations

* `Papers.arxiv_2401_02077.IsOptimalBinaryLinearCode`: predicate stating that no `[n, k]_2` binary
  linear code has minimum Hamming distance strictly greater than `d`.
* `Papers.arxiv_2401_02077.isOptimalBinaryLinearCode_def`,
  `Papers.arxiv_2401_02077.isOptimalBinaryLinearCode_iff_not_hasLinearCodeParams`: definitional
  unfolding and equivalence with `¬ TauCeti.HasLinearCodeParams (ZMod 2) n k (d + 1)`.
* `Papers.arxiv_2401_02077.isOptimalBinaryLinearCode_7_3_4` ..
  `Papers.arxiv_2401_02077.isOptimalBinaryLinearCode_17_9_5`: unconditional optimality proofs for
  all 20 parameter triples in Tables 1–3.

## Source correspondence

* Supports Section 4 (`\label{sec:Numer}`, line 403, and Tables 1–3 captions at lines 539, 574,
  649) of `main.tex` (`arXiv:2401.02077v1`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2401_02077

section BinaryOptimality

local instance instFactPrimeTwoOptimality : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Predicate stating that `[n, k, d]_2` achieves the maximum possible minimum Hamming distance
among all `k`-dimensional binary linear codes of length `n`. -/
def IsOptimalBinaryLinearCode (n k d : ℕ) : Prop :=
  ∀ E : TauCeti.LinearCode (ZMod 2) (Fin n),
    Module.finrank (ZMod 2) E = k →
      (E : Set (Fin n → ZMod 2)).hammingMinDist ≤ d

/-- Definitional unfolding of `IsOptimalBinaryLinearCode`. -/
theorem isOptimalBinaryLinearCode_def (n k d : ℕ) :
    IsOptimalBinaryLinearCode n k d ↔
      ∀ E : TauCeti.LinearCode (ZMod 2) (Fin n),
        Module.finrank (ZMod 2) E = k →
          (E : Set (Fin n → ZMod 2)).hammingMinDist ≤ d := Iff.rfl

/-- `IsOptimalBinaryLinearCode n k d` (for `1 ≤ k`) is equivalent to the nonexistence of a
binary `[n, k, d + 1]_2` linear code (`¬ TauCeti.HasLinearCodeParams (ZMod 2) n k (d + 1)`). -/
theorem isOptimalBinaryLinearCode_iff_not_hasLinearCodeParams {n k d : ℕ} (hk : 1 ≤ k) :
    IsOptimalBinaryLinearCode n k d ↔ ¬ TauCeti.HasLinearCodeParams (ZMod 2) n k (d + 1) := by
  rw [isOptimalBinaryLinearCode_def, TauCeti.hasLinearCodeParams_iff]
  constructor
  · rintro hopt ⟨E, hdim, hdist⟩
    have hE_ne : E.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
      have hE : E = ⊥ := Submodule.ext fun x ↦ SetLike.ext_iff.mp hbot x
      rw [hE, finrank_bot] at hdim
      omega
    have hle : d + 1 ≤ (E : Set (Fin n → ZMod 2)).hammingMinDist := by
      rw [show (E : Set (Fin n → ZMod 2)) = (E.toAddSubgroup : Set (Fin n → ZMod 2)) from rfl,
        Set.le_hammingMinDist_iff_hammingNorm hE_ne]
      exact hdist
    have hoptE := hopt E hdim
    omega
  · intro hno E hdim
    by_contra hgt
    have hE_ne : E.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
      have hE : E = ⊥ := Submodule.ext fun x ↦ SetLike.ext_iff.mp hbot x
      rw [hE, finrank_bot] at hdim
      omega
    apply hno
    refine ⟨E, hdim, fun c hc hc0 ↦ ?_⟩
    have hmin : (E : Set (Fin n → ZMod 2)).hammingMinDist ≤ hammingNorm c :=
      Set.hammingMinDist_le_hammingNorm E.zero_mem hc hc0
    omega

private lemma zmod2_eq_zero_or_one' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma hasLinearCodeParams_of_griesmer_le {n k d : ℕ} (hk : 1 ≤ k)
    (h : TauCeti.HasLinearCodeParams (ZMod 2) n k d) :
    TauCeti.griesmerBound 2 k d ≤ n := by
  obtain ⟨E, hdim, hdist⟩ := TauCeti.hasLinearCodeParams_iff.mp h
  have hE : E ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hE_add : E.toAddSubgroup ≠ ⊥ := fun hbot ↦
    hE (Submodule.ext fun x ↦ SetLike.ext_iff.mp hbot x)
  have hd_le : d ≤ (E : Set (Fin n → ZMod 2)).hammingMinDist := by
    rw [show (E : Set (Fin n → ZMod 2)) = (E.toAddSubgroup : Set (Fin n → ZMod 2)) from rfl,
      Set.le_hammingMinDist_iff_hammingNorm hE_add]
    exact hdist
  have hgr := TauCeti.griesmerBound_le_card hE
  rw [ZMod.card 2, Fintype.card_fin, hdim] at hgr
  exact (TauCeti.griesmerBound_mono_right hd_le 2 k).trans hgr

private lemma hasLinearCodeParams_of_spherePacking_le {n k d t : ℕ} (hk : 1 ≤ k)
    (ht : 2 * t + 1 ≤ d) (h : TauCeti.HasLinearCodeParams (ZMod 2) n k d) :
    2 ^ k * TauCeti.hammingBallVolume 2 n t ≤ 2 ^ n := by
  classical
  obtain ⟨E, hdim, hdist⟩ := TauCeti.hasLinearCodeParams_iff.mp h
  have hE_add : E.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    have hE : E = ⊥ := Submodule.ext fun x ↦ SetLike.ext_iff.mp hbot x
    rw [hE, finrank_bot] at hdim
    omega
  have hcardE : Nat.card (E : Set (Fin n → ZMod 2)) = 2 ^ k := by
    change Nat.card E = 2 ^ k
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2, hdim]
  have hd_le : 2 * t + 1 ≤ (E : Set (Fin n → ZMod 2)).hammingMinDist := by
    refine ht.trans ?_
    rw [show (E : Set (Fin n → ZMod 2)) = (E.toAddSubgroup : Set (Fin n → ZMod 2)) from rfl,
      Set.le_hammingMinDist_iff_hammingNorm hE_add]
    exact hdist
  have hsp := TauCeti.sphere_packing_bound (C := (E : Set (Fin n → ZMod 2))) (t := t)
    (Or.inr hd_le)
  rw [hcardE, ZMod.card 2, Fintype.card_fin] at hsp
  exact hsp

private lemma isOptimalBinaryLinearCode_of_griesmer {n k d : ℕ} (hk : 1 ≤ k)
    (hgt : n < TauCeti.griesmerBound 2 k (d + 1)) :
    IsOptimalBinaryLinearCode n k d :=
  (isOptimalBinaryLinearCode_iff_not_hasLinearCodeParams hk).mpr fun h ↦
    Nat.not_le_of_gt hgt (hasLinearCodeParams_of_griesmer_le hk h)

private lemma isOptimalBinaryLinearCode_of_spherePacking {n k d t : ℕ} (hk : 1 ≤ k)
    (ht : 2 * t + 1 ≤ d + 1)
    (hgt : 2 ^ n < 2 ^ k * TauCeti.hammingBallVolume 2 n t) :
    IsOptimalBinaryLinearCode n k d :=
  (isOptimalBinaryLinearCode_iff_not_hasLinearCodeParams hk).mpr fun h ↦
    Nat.not_le_of_gt hgt (hasLinearCodeParams_of_spherePacking_le hk ht h)

private lemma hasLinearCodeParams_puncture_step {m k d : ℕ} (hd : 1 ≤ d)
    (h : TauCeti.HasLinearCodeParams (ZMod 2) (m + 1) k (d + 1)) :
    TauCeti.HasLinearCodeParams (ZMod 2) m k d := by
  obtain ⟨E, hdim, hdist⟩ := TauCeti.hasLinearCodeParams_iff.mp h
  let i₀ : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
  let e₀ : Fin (m + 1) → ZMod 2 := Pi.single i₀ (1 : ZMod 2)
  have hnot_single : e₀ ∉ E := fun hmem ↦ by
    have hne : e₀ ≠ 0 := fun h0 ↦ by
      have hi := congrFun h0 i₀
      simp [e₀] at hi
    have hwt1 : hammingNorm e₀ = 1 := by
      rw [hammingNorm]
      have hfilt : Finset.univ.filter (fun i : Fin (m + 1) ↦ e₀ i ≠ 0) = {i₀} := by
        ext i
        simp only [e₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Pi.single_apply]
        by_cases hi : i = i₀ <;> simp [hi]
      rw [hfilt, Finset.card_singleton]
    have hge := hdist _ hmem hne
    omega
  have hdim' : Module.finrank (ZMod 2) (TauCeti.punctureAt E i₀) = k := by
    rw [TauCeti.finrank_punctureAt_of_single_notMem E hnot_single, hdim]
  have hcard : Fintype.card ({i₀}ᶜ : Set (Fin (m + 1))) = m := by
    rw [Fintype.card_compl_set, Fintype.card_fin]
    simp
  refine TauCeti.hasLinearCodeParams_of_fintype hcard (TauCeti.punctureAt E i₀) hdim' ?_
  intro y hy hy0
  obtain ⟨x, hxE, hxy⟩ := TauCeti.mem_punctureAt.mp hy
  have hx0 : x ≠ 0 := fun h0 ↦ hy0 (funext fun j ↦ by rw [← hxy j, h0]; rfl)
  have hdecomp :=
    TauCeti.hammingNorm_eq_domRestrict_add_domRestrict_compl ({i₀}ᶜ : Set (Fin (m + 1))) x
  have hdom1 : ({i₀}ᶜ : Set (Fin (m + 1))).domRestrict x = y := funext hxy
  have hdom2_le : hammingNorm (({i₀}ᶜ : Set (Fin (m + 1)))ᶜ.domRestrict x) ≤ 1 := by
    rw [hammingNorm]
    calc (Finset.univ.filter (fun j : ↥(({i₀}ᶜ : Set (Fin (m + 1)))ᶜ) ↦
            (({i₀}ᶜ : Set (Fin (m + 1)))ᶜ.domRestrict x) j ≠ 0)).card
        ≤ Fintype.card ↥(({i₀}ᶜ : Set (Fin (m + 1)))ᶜ) := Finset.card_le_univ _
      _ = 1 := by
          rw [Fintype.card_compl_set, Fintype.card_compl_set, Fintype.card_fin]
          simp
  have hx_ge := hdist x hxE hx0
  rw [hdom1] at hdecomp
  omega

private lemma hasLinearCodeParams_parityExt_of_odd {n k t : ℕ}
    (h : TauCeti.HasLinearCodeParams (ZMod 2) n k (2 * t + 1)) :
    TauCeti.HasLinearCodeParams (ZMod 2) (n + 1) k (2 * t + 2) := by
  obtain ⟨E, hdim, hdist⟩ := TauCeti.hasLinearCodeParams_iff.mp h
  let extMap : (Fin n → ZMod 2) →ₗ[ZMod 2] (Option (Fin n) → ZMod 2) :=
    { toFun := fun x ↦ Option.rec (∑ i : Fin n, x i) x
      map_add' := fun x y ↦ by
        ext (_ | i) <;> simp [Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by
        ext (_ | i) <;> simp [Finset.mul_sum] }
  have hinj : Function.Injective extMap := fun x y hxy ↦
    funext fun i ↦ congrFun hxy (some i)
  let E' : TauCeti.LinearCode (ZMod 2) (Option (Fin n)) := E.map extMap
  have hdim' : Module.finrank (ZMod 2) E' = k := by
    dsimp [E']
    rw [← (Submodule.equivMapOfInjective extMap hinj E).finrank_eq]
    exact hdim
  have hcard : Fintype.card (Option (Fin n)) = n + 1 := by simp
  refine TauCeti.hasLinearCodeParams_of_fintype hcard E' hdim' ?_
  intro y hy hy0
  obtain ⟨x, hxE, rfl⟩ := Submodule.mem_map.mp hy
  have hx0 : x ≠ 0 := fun h0 ↦ hy0 (by simp [h0])
  have hx_ge : 2 * t + 1 ≤ hammingNorm x := hdist x hxE hx0
  have hsum_cast : (∑ i : Fin n, x i) = (hammingNorm x : ZMod 2) := by
    rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases zmod2_eq_zero_or_one' (x i) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hwt_ext : hammingNorm (extMap x) =
      (if (∑ i : Fin n, x i) ≠ 0 then 1 else 0) + hammingNorm x := by
    rw [hammingNorm, hammingNorm, Finset.card_filter, Finset.card_filter, Fintype.sum_option]
    rfl
  rw [hwt_ext, hsum_cast]
  rcases Nat.mod_two_eq_zero_or_one (hammingNorm x) with heven | hodd
  · omega
  · have hne0 : ((hammingNorm x : ℕ) : ZMod 2) ≠ 0 := by
      intro h0
      have hdvd : 2 ∣ hammingNorm x := (ZMod.natCast_eq_zero_iff (hammingNorm x) 2).mp h0
      omega
    simp only [hne0, ne_eq, not_false_eq_true, ↓reduceIte]
    omega

private lemma not_hasLinearCodeParams_six_via_residual {n k : ℕ} (hk : 2 ≤ k)
    (hsp : 2 ^ (n - 6) < 2 ^ (k - 1) * TauCeti.hammingBallVolume 2 (n - 6) 1)
    (hgr : n < TauCeti.griesmerBound 2 k 7) :
    ¬ TauCeti.HasLinearCodeParams (ZMod 2) n k 6 := by
  intro h
  obtain ⟨E, hdim, hdist⟩ := TauCeti.hasLinearCodeParams_iff.mp h
  by_cases hex6 : ∃ c ∈ E, hammingNorm c = 6
  · obtain ⟨c, hcE, hcw⟩ := hex6
    have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0] at hcw
    have hkE : 2 ≤ Module.finrank (ZMod 2) E := by omega
    have hw_lt : (Fintype.card (ZMod 2) - 1) * hammingNorm c < Fintype.card (ZMod 2) * 6 := by
      rw [ZMod.card 2, hcw]; omega
    have hdimR : Module.finrank (ZMod 2) (TauCeti.residualCode E c) = k - 1 := by
      have h := TauCeti.finrank_residualCode_of_lt hdist hcE hc0 hw_lt
      omega
    have hcardZ : Fintype.card ↥(TauCeti.zeroCoords c) = n - 6 := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun i : Fin n ↦ c i = 0)
      have hzero_eq : (Finset.univ.filter fun i : Fin n ↦ c i = 0).card =
          Fintype.card ↥(TauCeti.zeroCoords c) := by
        rw [Fintype.card_ofFinset]
        rfl
      have hsupp_eq : (Finset.univ.filter fun i : Fin n ↦ ¬ c i = 0).card = 6 := by
        simpa [hammingNorm] using hcw
      rw [Finset.card_univ, Fintype.card_fin, hzero_eq, hsupp_eq] at hpart
      omega
    have hparamsR : TauCeti.HasLinearCodeParams (ZMod 2) (n - 6) (k - 1) 3 := by
      refine TauCeti.hasLinearCodeParams_of_fintype hcardZ (TauCeti.residualCode E c) hdimR ?_
      intro y hy hy0
      have hres := TauCeti.add_ceilDiv_sub_le_hammingNorm_of_mem_residualCode
        hdist hcE hy hy0
      rw [ZMod.card 2, hcw] at hres
      omega
    exact Nat.not_le_of_gt hsp
      (hasLinearCodeParams_of_spherePacking_le (by omega) (t := 1) (by decide) hparamsR)
  · push Not at hex6
    have hparams7 : TauCeti.HasLinearCodeParams (ZMod 2) n k 7 := by
      refine TauCeti.hasLinearCodeParams_iff.mpr ⟨E, hdim, fun c hc hc0 ↦ ?_⟩
      have h6 := hdist c hc hc0
      have hne6 := hex6 c hc
      omega
    exact Nat.not_le_of_gt hgr (hasLinearCodeParams_of_griesmer_le (by omega) hparams7)

/-- Distance-optimality of `[7, 3, 4]_2`. -/
theorem isOptimalBinaryLinearCode_7_3_4 : IsOptimalBinaryLinearCode 7 3 4 :=
  isOptimalBinaryLinearCode_of_griesmer (by decide) (by
    simp [TauCeti.griesmerBound_def, Finset.sum_range_succ])

/-- Distance-optimality of `[7, 4, 3]_2`. -/
theorem isOptimalBinaryLinearCode_7_4_3 : IsOptimalBinaryLinearCode 7 4 3 :=
  isOptimalBinaryLinearCode_of_griesmer (by decide) (by
    simp [TauCeti.griesmerBound_def, Finset.sum_range_succ])

/-- Distance-optimality of `[9, 2, 6]_2`. -/
theorem isOptimalBinaryLinearCode_9_2_6 : IsOptimalBinaryLinearCode 9 2 6 :=
  isOptimalBinaryLinearCode_of_griesmer (by decide) (by
    simp [TauCeti.griesmerBound_def, Finset.sum_range_succ])

/-- Distance-optimality of `[9, 6, 2]_2`. -/
theorem isOptimalBinaryLinearCode_9_6_2 : IsOptimalBinaryLinearCode 9 6 2 :=
  isOptimalBinaryLinearCode_of_spherePacking (t := 1) (by decide) (by decide) (by
    simp [TauCeti.hammingBallVolume_def, TauCeti.hammingSphereVolume_def])

/-- Distance-optimality of `[9, 7, 2]_2`. -/
theorem isOptimalBinaryLinearCode_9_7_2 : IsOptimalBinaryLinearCode 9 7 2 :=
  isOptimalBinaryLinearCode_of_spherePacking (t := 1) (by decide) (by decide) (by
    simp [TauCeti.hammingBallVolume_def, TauCeti.hammingSphereVolume_def])

/-- Distance-optimality of `[9, 8, 2]_2`. -/
theorem isOptimalBinaryLinearCode_9_8_2 : IsOptimalBinaryLinearCode 9 8 2 :=
  isOptimalBinaryLinearCode_of_spherePacking (t := 1) (by decide) (by decide) (by
    simp [TauCeti.hammingBallVolume_def, TauCeti.hammingSphereVolume_def])

/-- Distance-optimality of `[15, 2, 10]_2`. -/
theorem isOptimalBinaryLinearCode_15_2_10 : IsOptimalBinaryLinearCode 15 2 10 :=
  isOptimalBinaryLinearCode_of_griesmer (by decide) (by
    simp [TauCeti.griesmerBound_def, Finset.sum_range_succ])

/-- Distance-optimality of `[15, 4, 8]_2`. -/
theorem isOptimalBinaryLinearCode_15_4_8 : IsOptimalBinaryLinearCode 15 4 8 :=
  isOptimalBinaryLinearCode_of_griesmer (by decide) (by
    simp [TauCeti.griesmerBound_def, Finset.sum_range_succ])

/-- Distance-optimality of `[15, 5, 7]_2`. -/
theorem isOptimalBinaryLinearCode_15_5_7 : IsOptimalBinaryLinearCode 15 5 7 :=
  isOptimalBinaryLinearCode_of_griesmer (by decide) (by
    simp [TauCeti.griesmerBound_def, Finset.sum_range_succ])

/-- Distance-optimality of `[15, 6, 6]_2`. -/
theorem isOptimalBinaryLinearCode_15_6_6 : IsOptimalBinaryLinearCode 15 6 6 :=
  isOptimalBinaryLinearCode_of_griesmer (by decide) (by
    simp [TauCeti.griesmerBound_def, Finset.sum_range_succ])

/-- Distance-optimality of `[15, 7, 5]_2`. -/
theorem isOptimalBinaryLinearCode_15_7_5 : IsOptimalBinaryLinearCode 15 7 5 :=
  (isOptimalBinaryLinearCode_iff_not_hasLinearCodeParams (by decide)).mpr
    (not_hasLinearCodeParams_six_via_residual (by decide)
      (by simp [TauCeti.hammingBallVolume_def, TauCeti.hammingSphereVolume_def])
      (by simp [TauCeti.griesmerBound_def, Finset.sum_range_succ]))

/-- Distance-optimality of `[15, 8, 4]_2`. -/
theorem isOptimalBinaryLinearCode_15_8_4 : IsOptimalBinaryLinearCode 15 8 4 :=
  (isOptimalBinaryLinearCode_iff_not_hasLinearCodeParams (by decide)).mpr fun h ↦
    not_hasLinearCodeParams_six_via_residual (by decide)
      (by simp [TauCeti.hammingBallVolume_def, TauCeti.hammingSphereVolume_def])
      (by simp [TauCeti.griesmerBound_def, Finset.sum_range_succ])
      (hasLinearCodeParams_parityExt_of_odd (t := 2) h)

/-- Distance-optimality of `[15, 9, 4]_2`. -/
theorem isOptimalBinaryLinearCode_15_9_4 : IsOptimalBinaryLinearCode 15 9 4 :=
  isOptimalBinaryLinearCode_of_spherePacking (t := 2) (by decide) (by decide) (by
    simp only [Nat.reducePow, TauCeti.hammingBallVolume_succ, TauCeti.hammingBallVolume_zero_right,
      zero_add, Nat.reduceAdd, TauCeti.hammingSphereVolume_def, Nat.choose_one_right]
    decide)

/-- Distance-optimality of `[15, 10, 4]_2`. -/
theorem isOptimalBinaryLinearCode_15_10_4 : IsOptimalBinaryLinearCode 15 10 4 :=
  isOptimalBinaryLinearCode_of_spherePacking (t := 2) (by decide) (by decide) (by
    simp only [Nat.reducePow, TauCeti.hammingBallVolume_succ, TauCeti.hammingBallVolume_zero_right,
      zero_add, Nat.reduceAdd, TauCeti.hammingSphereVolume_def, Nat.choose_one_right]
    decide)

/-- Distance-optimality of `[15, 11, 3]_2`. -/
theorem isOptimalBinaryLinearCode_15_11_3 : IsOptimalBinaryLinearCode 15 11 3 :=
  (isOptimalBinaryLinearCode_iff_not_hasLinearCodeParams (by decide)).mpr fun h ↦
    Nat.not_le_of_gt
      (by simp [TauCeti.hammingBallVolume_def, TauCeti.hammingSphereVolume_def] :
        2 ^ 14 < 2 ^ 11 * TauCeti.hammingBallVolume 2 14 1)
      (hasLinearCodeParams_of_spherePacking_le (by decide) (t := 1) (by decide)
        (hasLinearCodeParams_puncture_step (by decide) h))

/-- Distance-optimality of `[15, 12, 2]_2`. -/
theorem isOptimalBinaryLinearCode_15_12_2 : IsOptimalBinaryLinearCode 15 12 2 :=
  isOptimalBinaryLinearCode_of_spherePacking (t := 1) (by decide) (by decide) (by
    simp [TauCeti.hammingBallVolume_def, TauCeti.hammingSphereVolume_def])

/-- Distance-optimality of `[15, 13, 2]_2`. -/
theorem isOptimalBinaryLinearCode_15_13_2 : IsOptimalBinaryLinearCode 15 13 2 :=
  isOptimalBinaryLinearCode_of_spherePacking (t := 1) (by decide) (by decide) (by
    simp [TauCeti.hammingBallVolume_def, TauCeti.hammingSphereVolume_def])

/-- Distance-optimality of `[15, 14, 2]_2`. -/
theorem isOptimalBinaryLinearCode_15_14_2 : IsOptimalBinaryLinearCode 15 14 2 :=
  isOptimalBinaryLinearCode_of_spherePacking (t := 1) (by decide) (by decide) (by
    simp [TauCeti.hammingBallVolume_def, TauCeti.hammingSphereVolume_def])

/-- Distance-optimality of `[17, 8, 6]_2`. -/
theorem isOptimalBinaryLinearCode_17_8_6 : IsOptimalBinaryLinearCode 17 8 6 :=
  (isOptimalBinaryLinearCode_iff_not_hasLinearCodeParams (by decide)).mpr fun h ↦
    Nat.not_le_of_gt
      (by simp [TauCeti.griesmerBound_def, Finset.sum_range_succ] :
        18 < TauCeti.griesmerBound 2 8 8)
      (hasLinearCodeParams_of_griesmer_le (by decide)
        (hasLinearCodeParams_parityExt_of_odd (t := 3) h))

/-- Distance-optimality of `[17, 9, 5]_2`. -/
theorem isOptimalBinaryLinearCode_17_9_5 : IsOptimalBinaryLinearCode 17 9 5 :=
  (isOptimalBinaryLinearCode_iff_not_hasLinearCodeParams (by decide)).mpr
    (not_hasLinearCodeParams_six_via_residual (by decide)
      (by simp [TauCeti.hammingBallVolume_def, TauCeti.hammingSphereVolume_def])
      (by simp [TauCeti.griesmerBound_def, Finset.sum_range_succ]))

end BinaryOptimality

end Papers.arxiv_2401_02077
