module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Sawicki, "Compactness in Lorentz
   sequence spaces", arXiv:2406.09565, https://arxiv.org/abs/2406.09565. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09565.LorentzSpace

/-!
# Lorentz Sequence Banach Spaces and Theorem 2.1

This module equips `LorentzSeq p hp w` with its Banach space structure (`NormedAddCommGroup`,
`NormedSpace ℝ`, `CompleteSpace`), constructs the continuous linear embedding `lpToLorentzSeqCLM`
from Mathlib's `lp`, and proves Sawicki's Theorem 2.1 (`iSup_embedding_eLorentzPermSum`,
`LorentzSeq.norm_eq_iSup_embedding`) identifying the permutation supremum with the injection
supremum.
-/

@[expose] public section

namespace Papers.arxiv_2406_09565

open Filter Finset
open scoped NNReal ENNReal

/-! ### The Banach space `LorentzSeq p hp w` -/

namespace LorentzSeq

variable {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}

/-- The zero sequence in `LorentzSeq p hp w`. -/
instance instZero : Zero (LorentzSeq p hp w) where
  zero := ⟨0, MemLorentzSeq.zero (zero_lt_one.trans_le hp) w⟩

/-- Pointwise addition on `LorentzSeq p hp w`. -/
instance instAdd : Add (LorentzSeq p hp w) where
  add a b := ⟨⇑a + ⇑b, a.mem_lorentz.add hp w.nonneg b.mem_lorentz⟩

/-- Pointwise negation on `LorentzSeq p hp w`. -/
instance instNeg : Neg (LorentzSeq p hp w) where
  neg a := ⟨-⇑a, a.mem_lorentz.neg⟩

/-- Pointwise subtraction on `LorentzSeq p hp w`. -/
instance instSub : Sub (LorentzSeq p hp w) where
  sub a b := ⟨⇑a - ⇑b, a.mem_lorentz.sub hp w.nonneg b.mem_lorentz⟩

/-- Pointwise natural scalar multiplication on `LorentzSeq p hp w`. -/
instance instSMulNat : SMul ℕ (LorentzSeq p hp w) where
  smul n a := ⟨n • ⇑a, by
    have h : n • ⇑a = (n : ℝ) • ⇑a := by
      ext i
      simp [nsmul_eq_mul]
    rw [h]
    exact a.mem_lorentz.smul (zero_lt_one.trans_le hp) w (n : ℝ)⟩

/-- Pointwise integer scalar multiplication on `LorentzSeq p hp w`. -/
instance instSMulInt : SMul ℤ (LorentzSeq p hp w) where
  smul z a := ⟨z • ⇑a, by
    have h : z • ⇑a = (z : ℝ) • ⇑a := by
      ext i
      simp [zsmul_eq_mul]
    rw [h]
    exact a.mem_lorentz.smul (zero_lt_one.trans_le hp) w (z : ℝ)⟩

/-- Pointwise real scalar multiplication on `LorentzSeq p hp w`. -/
instance instSMul : SMul ℝ (LorentzSeq p hp w) where
  smul c a := ⟨c • ⇑a, a.mem_lorentz.smul (zero_lt_one.trans_le hp) w c⟩

@[simp]
theorem coe_zero : ⇑(0 : LorentzSeq p hp w) = 0 :=
  rfl

@[simp]
theorem coe_add (a b : LorentzSeq p hp w) : ⇑(a + b) = ⇑a + ⇑b :=
  rfl

@[simp]
theorem coe_neg (a : LorentzSeq p hp w) : ⇑(-a) = -⇑a :=
  rfl

@[simp]
theorem coe_sub (a b : LorentzSeq p hp w) : ⇑(a - b) = ⇑a - ⇑b :=
  rfl

@[simp]
theorem coe_smul (c : ℝ) (a : LorentzSeq p hp w) : ⇑(c • a) = c • ⇑a :=
  rfl

@[simp]
theorem zero_apply (i : ℕ) : (0 : LorentzSeq p hp w) i = 0 :=
  rfl

@[simp]
theorem add_apply (a b : LorentzSeq p hp w) (i : ℕ) : (a + b) i = a i + b i :=
  rfl

@[simp]
theorem neg_apply (a : LorentzSeq p hp w) (i : ℕ) : (-a) i = -a i :=
  rfl

@[simp]
theorem sub_apply (a b : LorentzSeq p hp w) (i : ℕ) : (a - b) i = a i - b i :=
  rfl

@[simp]
theorem smul_apply (c : ℝ) (a : LorentzSeq p hp w) (i : ℕ) : (c • a) i = c * a i :=
  rfl

/-- Additive commutative group structure on `LorentzSeq p hp w`. -/
instance instAddCommGroup : AddCommGroup (LorentzSeq p hp w) :=
  Function.Injective.addCommGroup DFunLike.coe DFunLike.coe_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Coercion from `LorentzSeq p hp w` to `ℕ → ℝ` as an `AddMonoidHom`. -/
def coeAddHom : LorentzSeq p hp w →+ (ℕ → ℝ) where
  toFun := DFunLike.coe
  map_zero' := coe_zero
  map_add' := coe_add

@[simp]
theorem coeAddHom_apply (a : LorentzSeq p hp w) : coeAddHom a = ⇑a :=
  rfl

@[simp]
theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → LorentzSeq p hp w) :
    ⇑(∑ i ∈ s, f i) = ∑ i ∈ s, ⇑(f i) :=
  map_sum coeAddHom f s

/-- Pointwise evaluation of a finite sum in `LorentzSeq p hp w`. -/
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → LorentzSeq p hp w) (k : ℕ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  simp only [coe_sum, Finset.sum_apply]

/-- Normed additive commutative group structure on `LorentzSeq p hp w`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (LorentzSeq p hp w) :=
  fast_instance% AddGroupNorm.toNormedAddCommGroup
    { toFun := fun a ↦ (eLorentzNorm p w a).toReal
      map_zero' := by
        have hp_pos : 0 < p := zero_lt_one.trans_le hp
        simp [coe_zero, eLorentzNorm_zero hp_pos]
      neg' := fun a ↦ by simp [coe_neg, eLorentzNorm_neg]
      add_le' := fun a b ↦ by
        rw [coe_add, ← ENNReal.toReal_add a.mem_lorentz.ne b.mem_lorentz.ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨a.mem_lorentz.ne, b.mem_lorentz.ne⟩)
          (eLorentzNorm_add_le hp w.nonneg a b)
      eq_zero_of_map_eq_zero' := fun a ha ↦ by
        have hp_pos : 0 < p := zero_lt_one.trans_le hp
        have hzero : eLorentzNorm p w a = 0 :=
          (ENNReal.toReal_eq_zero_iff (eLorentzNorm p w a)).mp ha |>.resolve_right
            a.mem_lorentz.ne
        exact DFunLike.coe_injective
          (eq_zero_of_eLorentzNorm_eq_zero hp_pos (w.pos 0) hzero) }

/-- Definitional formula for the norm on `LorentzSeq p hp w`. -/
theorem norm_def (a : LorentzSeq p hp w) : ‖a‖ = (eLorentzNorm p w a).toReal :=
  rfl

/-- `eLorentzNorm p w a` equals `ENNReal.ofReal ‖a‖` for `a : LorentzSeq p hp w`. -/
theorem eLorentzNorm_eq_ofReal_norm (a : LorentzSeq p hp w) :
    eLorentzNorm p w a = ENNReal.ofReal ‖a‖ := by
  rw [norm_def, ENNReal.ofReal_toReal a.mem_lorentz.ne]

/-- `eLorentzNorm p w a ^ p` equals `ENNReal.ofReal (‖a‖ ^ p)` for `a : LorentzSeq p hp w`. -/
theorem eLorentzNorm_rpow_eq_ofReal_norm_rpow (a : LorentzSeq p hp w) :
    eLorentzNorm p w a ^ p = ENNReal.ofReal (‖a‖ ^ p) := by
  rw [eLorentzNorm_eq_ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg a)
    (zero_le_one.trans hp)]

/-- Every permutation gives a summable weighted series on `LorentzSeq`. -/
theorem summable_perm (a : LorentzSeq p hp w) (σ : Equiv.Perm ℕ) :
    Summable (fun i : ℕ ↦ |a (σ i)| ^ p * w i) :=
  a.mem_lorentz.summable_perm (zero_lt_one.trans_le hp) w.nonneg σ

/-- For any permutation `σ`, `∑' i, |a (σ i)| ^ p * w i ≤ ‖a‖ ^ p`. -/
theorem tsum_perm_le_norm_rpow (a : LorentzSeq p hp w) (σ : Equiv.Perm ℕ) :
    ∑' i : ℕ, |a (σ i)| ^ p * w i ≤ ‖a‖ ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hle : ENNReal.ofReal (∑' i : ℕ, |a (σ i)| ^ p * w i) ≤ ENNReal.ofReal (‖a‖ ^ p) := by
    rw [← eLorentzPermSum_eq_of_summable w.nonneg (a.summable_perm σ),
      ← eLorentzNorm_rpow_eq_ofReal_norm_rpow a]
    exact eLorentzPermSum_perm_le_eLorentzNorm_rpow hp_pos w a σ
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (norm_nonneg a) p)).mp hle

/-- The `p`-th power of `‖a‖` equals the supremum over all permutations `σ : Equiv.Perm ℕ` of
`∑' i, |a (σ i)| ^ p * w i`. -/
theorem norm_rpow_eq_iSup_perm (a : LorentzSeq p hp w) :
    ‖a‖ ^ p = ⨆ σ : Equiv.Perm ℕ, ∑' i : ℕ, |a (σ i)| ^ p * w i := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine (ciSup_eq_of_forall_le_of_forall_lt_exists_gt (a.tsum_perm_le_norm_rpow)
    fun M hM ↦ ?_).symm
  by_cases hM0 : M < 0
  · exact ⟨Equiv.refl ℕ, hM0.trans_le (tsum_nonneg fun i ↦
      mul_nonneg (by positivity) (w.nonneg i))⟩
  · have hM_nonneg : 0 ≤ M := not_lt.mp hM0
    have hpos_rpow : 0 < ‖a‖ ^ p := lt_of_le_of_lt hM_nonneg hM
    have hlt : ENNReal.ofReal M < ⨆ σ : Equiv.Perm ℕ, eLorentzPermSum a p w σ := by
      rw [← eLorentzNorm_rpow hp_pos, eLorentzNorm_rpow_eq_ofReal_norm_rpow]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_rpow).mpr hM
    obtain ⟨σ, hσ⟩ := lt_iSup_iff.mp hlt
    refine ⟨σ, ?_⟩
    rw [eLorentzPermSum_eq_of_summable w.nonneg (a.summable_perm σ)] at hσ
    by_contra hle
    push Not at hle
    exact hσ.not_ge (ENNReal.ofReal_le_ofReal hle)

/-- Every coordinate satisfies `|a k| ≤ ‖a‖`. -/
theorem abs_apply_le_norm (a : LorentzSeq p hp w) (k : ℕ) : |a k| ≤ ‖a‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hpow : |a k| ^ p ≤ ‖a‖ ^ p := by
    let τ : Equiv.Perm ℕ := Equiv.swap 0 k
    have hterm : |a k| ^ p = |a (τ 0)| ^ p * w 0 := by simp [τ]
    calc
      |a k| ^ p = |a (τ 0)| ^ p * w 0 := hterm
      _ ≤ ∑' i : ℕ, |a (τ i)| ^ p * w i :=
        (a.summable_perm τ).le_tsum 0 fun i _ ↦ mul_nonneg (by positivity) (w.nonneg i)
      _ ≤ ‖a‖ ^ p := a.tsum_perm_le_norm_rpow τ
  exact (Real.rpow_le_rpow_iff (abs_nonneg _) (norm_nonneg _) hp_pos).mp hpow

/-- Bridge to `Memℓp`: for any permutation `σ`, `lorentzTermSeq a p w σ` lies in `ℓ^p`. -/
theorem memℓp_lorentzTermSeq (a : LorentzSeq p hp w) (σ : Equiv.Perm ℕ) :
    Memℓp (lorentzTermSeq a p w σ) (ENNReal.ofReal p) :=
  a.mem_lorentz.memℓp_lorentzTermSeq hp w.nonneg σ

/-- The norm on `LorentzSeq p hp w` equals the supremum over permutations of the `ℓ^p`-norms of
`lorentzTermLp a p w σ _`. -/
theorem norm_eq_iSup_lpNorm (a : LorentzSeq p hp w) :
    ‖a‖ = ⨆ σ : Equiv.Perm ℕ, ‖lorentzTermLp a p w σ (a.memℓp_lorentzTermSeq σ)‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine (ciSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ fun M hM ↦ ?_).symm
  · intro σ
    rw [← Real.rpow_le_rpow_iff (lp.norm_nonneg' _) (norm_nonneg a) hp_pos,
      lorentzTermLp_def, norm_lorentzTermLp_rpow hp_pos w.nonneg σ]
    exact a.tsum_perm_le_norm_rpow σ
  · by_cases hM0 : M < 0
    · exact ⟨Equiv.refl ℕ, hM0.trans_le (lp.norm_nonneg' _)⟩
    · have hM_nonneg : 0 ≤ M := not_lt.mp hM0
      have hM_rpow : M ^ p < ‖a‖ ^ p := Real.rpow_lt_rpow hM_nonneg hM hp_pos
      rw [norm_rpow_eq_iSup_perm] at hM_rpow
      have hbdd : BddAbove (Set.range fun σ : Equiv.Perm ℕ ↦ ∑' i : ℕ, |a (σ i)| ^ p * w i) :=
        ⟨‖a‖ ^ p, by rintro _ ⟨σ, rfl⟩; exact a.tsum_perm_le_norm_rpow σ⟩
      obtain ⟨σ, hσ⟩ := (lt_ciSup_iff hbdd).mp hM_rpow
      refine ⟨σ, ?_⟩
      rw [← Real.rpow_lt_rpow_iff hM_nonneg (lp.norm_nonneg' _) hp_pos, lorentzTermLp_def,
        norm_lorentzTermLp_rpow hp_pos w.nonneg σ]
      exact hσ

/-- Real vector space (`Module ℝ`) structure on `LorentzSeq p hp w`. -/
instance instModule : Module ℝ (LorentzSeq p hp w) :=
  Function.Injective.module ℝ coeAddHom DFunLike.coe_injective coe_smul

/-- Scalar multiplication scales the Lorentz norm by `|c|`. -/
theorem norm_smul_eq (c : ℝ) (a : LorentzSeq p hp w) : ‖c • a‖ = |c| * ‖a‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [norm_def, coe_smul, eLorentzNorm_smul hp_pos w,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c), norm_def]

/-- Real normed space structure on `LorentzSeq p hp w`. -/
instance instNormedSpace : NormedSpace ℝ (LorentzSeq p hp w) where
  norm_smul_le c a := le_of_eq (by simpa [Real.norm_eq_abs] using norm_smul_eq c a)

/-- Lower semicontinuity of the Lorentz norm under pointwise convergence along a `NeBot` filter. -/
theorem norm_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {C : ℝ}
    {F : ι → LorentzSeq p hp w} (hCF : ∀ᶠ k in l, ‖F k‖ ≤ C)
    {f : LorentzSeq p hp w} (hf : ∀ i : ℕ, Tendsto (fun k ↦ F k i) l (nhds (f i))) :
    ‖f‖ ≤ C := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨k₀, hk₀⟩ := hCF.exists
  have hC : 0 ≤ C := (norm_nonneg _).trans hk₀
  have hpow : ‖f‖ ^ p ≤ C ^ p := by
    rw [norm_rpow_eq_iSup_perm]
    refine ciSup_le fun σ ↦ ?_
    refine (f.summable_perm σ).tsum_le_of_sum_le fun s ↦ ?_
    have htend : Tendsto (fun k ↦ ∑ i ∈ s, |F k (σ i)| ^ p * w i) l
        (nhds (∑ i ∈ s, |f (σ i)| ^ p * w i)) := by
      refine tendsto_finsetSum s fun i _ ↦ ?_
      exact ((hf (σ i)).abs.rpow_const (Or.inr hp_pos.le)).mul_const (w i)
    refine le_of_tendsto htend (hCF.mono fun k hk ↦ ?_)
    have hsum_le : ∑ i ∈ s, |F k (σ i)| ^ p * w i ≤ ‖F k‖ ^ p := by
      refine le_trans ?_ ((F k).tsum_perm_le_norm_rpow σ)
      exact ((F k).summable_perm σ).sum_le_tsum s fun i _ ↦ mul_nonneg (by positivity) (w.nonneg i)
    exact hsum_le.trans (Real.rpow_le_rpow (norm_nonneg _) hk hp_pos.le)
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) hC hp_pos).mp hpow

/-- Pointwise limits of norm-bounded nets in `LorentzSeq p hp w` satisfy `MemLorentzSeq p w`. -/
theorem memLorentzSeq_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {C : ℝ}
    {F : ι → LorentzSeq p hp w} (hCF : ∀ᶠ k in l, ‖F k‖ ≤ C)
    {f : ℕ → ℝ} (hf : ∀ i : ℕ, Tendsto (fun k ↦ F k i) l (nhds (f i))) :
    MemLorentzSeq p w f := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine (memLorentzSeq_iff_exists_finset_le hp_pos w.nonneg).mpr ⟨C ^ p, fun σ s ↦ ?_⟩
  have htend : Tendsto (fun k ↦ ∑ i ∈ s, |F k (σ i)| ^ p * w i) l
      (nhds (∑ i ∈ s, |f (σ i)| ^ p * w i)) := by
    refine tendsto_finsetSum s fun i _ ↦ ?_
    exact ((hf (σ i)).abs.rpow_const (Or.inr hp_pos.le)).mul_const (w i)
  refine le_of_tendsto htend (hCF.mono fun k hk ↦ ?_)
  have hsum_le : ∑ i ∈ s, |F k (σ i)| ^ p * w i ≤ ‖F k‖ ^ p := by
    refine le_trans ?_ ((F k).tsum_perm_le_norm_rpow σ)
    exact ((F k).summable_perm σ).sum_le_tsum s fun i _ ↦ mul_nonneg (by positivity) (w.nonneg i)
  exact hsum_le.trans (Real.rpow_le_rpow (norm_nonneg _) hk hp_pos.le)

/-- Completeness (Banach space structure) of `LorentzSeq p hp w`. -/
instance instCompleteSpace : CompleteSpace (LorentzSeq p hp w) :=
  Metric.complete_of_cauchySeq_tendsto fun F hF ↦ by
    have hcoord : ∀ i : ℕ, CauchySeq (fun k ↦ F k i) := fun i ↦ by
      refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hF ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      calc
        dist (F m i) (F n i) = |(F m - F n) i| := by simp [Real.dist_eq]
        _ ≤ ‖F m - F n‖ := (F m - F n).abs_apply_le_norm i
        _ = dist (F m) (F n) := (dist_eq_norm _ _).symm
        _ < ε := hN m hm n hn
    choose f hf using fun i ↦ cauchySeq_tendsto_of_complete (hcoord i)
    obtain ⟨C, hC⟩ := hF.isBounded_range.exists_norm_le
    have hC_ev : ∀ᶠ k in atTop, ‖F k‖ ≤ C :=
      Eventually.of_forall fun k ↦ hC _ ⟨k, rfl⟩
    have hf_mem : MemLorentzSeq p w f := memLorentzSeq_of_tendsto hC_ev hf
    refine ⟨⟨f, hf_mem⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hF (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hbound : ∀ᶠ n in atTop, ‖F m - F n‖ ≤ ε / 2 :=
      eventually_atTop.mpr ⟨N, fun n hn ↦ by
        rw [← dist_eq_norm]
        exact (hN m hm n hn).le⟩
    have hlim : ∀ i : ℕ, Tendsto (fun n ↦ (F m - F n) i) atTop (nhds ((F m - ⟨f, hf_mem⟩) i)) :=
      fun i ↦ by
        simpa using (tendsto_const_nhds (x := F m i)).sub (hf i)
    have hdist : ‖F m - ⟨f, hf_mem⟩‖ ≤ ε / 2 := norm_le_of_tendsto hbound hlim
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hdist (half_lt_self hε)

end LorentzSeq

/-- Any sequence in `ℓ^p` belongs to `L_{p, w}` whenever `0 ≤ w i ≤ 1` for all `i`. -/
theorem memℓp_to_memLorentzSeq_of_le_one {p : ℝ} (hp : 0 < p) {w : ℕ → ℝ}
    (hw0 : ∀ i : ℕ, 0 ≤ w i) (hw1 : ∀ i : ℕ, w i ≤ 1) {f : ℕ → ℝ}
    (hf : Memℓp f (ENNReal.ofReal p)) :
    MemLorentzSeq p w f := by
  have hp_toReal : 0 < (ENNReal.ofReal p).toReal := by simpa [ENNReal.toReal_ofReal hp.le] using hp
  have hs_f : Summable (fun i : ℕ ↦ |f i| ^ p) := by
    simpa [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using hf.summable hp_toReal
  refine (memLorentzSeq_iff_exists_finset_le hp hw0).mpr ⟨∑' i : ℕ, |f i| ^ p, fun σ s ↦ ?_⟩
  calc
    ∑ i ∈ s, |f (σ i)| ^ p * w i
      ≤ ∑ i ∈ s, |f (σ i)| ^ p := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_of_le_one_right (by positivity) (hw1 i)
    _ = ∑ j ∈ s.image σ, |f j| ^ p :=
        (Finset.sum_image (f := fun j : ℕ ↦ |f j| ^ p) fun _ _ _ _ h ↦ σ.injective h).symm
    _ ≤ ∑' j : ℕ, |f j| ^ p := hs_f.sum_le_tsum (s.image σ) fun j _ ↦ by positivity

/-- Any sequence in `ℓ^p` belongs to `L_{p, w}` for a `WeightSequence` `w`. -/
theorem memℓp_to_memLorentzSeq {p : ℝ} (hp : 1 ≤ p) {w : WeightSequence} {f : ℕ → ℝ}
    (hf : Memℓp f (ENNReal.ofReal p)) :
    MemLorentzSeq p w f :=
  memℓp_to_memLorentzSeq_of_le_one (zero_lt_one.trans_le hp) w.nonneg w.le_one hf

/-- Linear embedding of `lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)` into `LorentzSeq p hp w`. -/
noncomputable def lpToLorentzSeqLM (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) :
    lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) →ₗ[ℝ] LorentzSeq p hp w where
  toFun f := ⟨⇑f, memℓp_to_memLorentzSeq hp (lp.memℓp f)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem lpToLorentzSeqLM_apply (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence)
    (f : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (i : ℕ) :
    lpToLorentzSeqLM p hp w f i = f i :=
  rfl

/-- Norm bound for the embedding from `ℓ^p` into `L_{p, w}`: `‖f‖_{p,w} ≤ ‖f‖_{ℓ^p}`. -/
theorem norm_lpToLorentzSeqLM_le (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence)
    (f : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :
    ‖lpToLorentzSeqLM p hp w f‖ ≤ ‖f‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_toReal : 0 < (ENNReal.ofReal p).toReal := by
    simpa [ENNReal.toReal_ofReal hp_pos.le] using hp_pos
  have hf_sum : Summable (fun i : ℕ ↦ |f i| ^ p) := by
    simpa [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs] using (lp.memℓp f).summable hp_toReal
  have hf_norm_rpow : ‖f‖ ^ p = ∑' i : ℕ, |f i| ^ p := by
    have h := lp.norm_rpow_eq_tsum hp_toReal f
    simpa [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs] using h
  have hrpow : ‖lpToLorentzSeqLM p hp w f‖ ^ p ≤ ‖f‖ ^ p := by
    rw [LorentzSeq.norm_rpow_eq_iSup_perm]
    refine ciSup_le fun σ ↦ ?_
    refine ((lpToLorentzSeqLM p hp w f).summable_perm σ).tsum_le_of_sum_le fun s ↦ ?_
    calc
      ∑ i ∈ s, |f (σ i)| ^ p * w i ≤ ∑ i ∈ s, |f (σ i)| ^ p := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_of_le_one_right (by positivity) (w.le_one i)
      _ = ∑ j ∈ s.image σ, |f j| ^ p :=
          (Finset.sum_image (f := fun j : ℕ ↦ |f j| ^ p) fun _ _ _ _ h ↦ σ.injective h).symm
      _ ≤ ∑' j : ℕ, |f j| ^ p := hf_sum.sum_le_tsum (s.image σ) fun j _ ↦ by positivity
      _ = ‖f‖ ^ p := hf_norm_rpow.symm
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (lp.norm_nonneg' f) hp_pos).mp hrpow

/-- Continuous linear embedding `lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) →L[ℝ] LorentzSeq p hp w`
with operator norm at most `1`. -/
noncomputable def lpToLorentzSeqCLM (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (w : WeightSequence) :
    lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) →L[ℝ] LorentzSeq p hp w :=
  (lpToLorentzSeqLM p hp w).mkContinuous 1 fun f ↦ by
    simpa only [one_mul] using norm_lpToLorentzSeqLM_le p hp w f

@[simp]
theorem lpToLorentzSeqCLM_apply (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (w : WeightSequence) (f : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (i : ℕ) :
    lpToLorentzSeqCLM p hp w f i = f i :=
  rfl

/-- Norm bound on `lpToLorentzSeqCLM`: `‖lpToLorentzSeqCLM p hp w f‖ ≤ ‖f‖`. -/
theorem norm_lpToLorentzSeqCLM_le (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (w : WeightSequence) (f : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :
    ‖lpToLorentzSeqCLM p hp w f‖ ≤ ‖f‖ :=
  norm_lpToLorentzSeqLM_le p hp w f

/-- The operator norm of `lpToLorentzSeqCLM p hp w` is at most `1`. -/
theorem norm_lpToLorentzSeqCLM_op_le (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (w : WeightSequence) :
    ‖lpToLorentzSeqCLM p hp w‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-! ### Equivalence of permutation and injection suprema -/

/-- Any injection `σ : ℕ ↪ ℕ` agrees on `{0, ..., n - 1}` with some permutation of `ℕ`. -/
theorem exists_perm_eqOn_range (σ : ℕ ↪ ℕ) (n : ℕ) :
    ∃ τ : Equiv.Perm ℕ, ∀ i < n, τ i = σ i := by
  induction n with
  | zero => exact ⟨Equiv.refl ℕ, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨τ₀, hτ₀⟩ := ih
    refine ⟨τ₀ * Equiv.swap n (τ₀.symm (σ n)), fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · have hne_n : i ≠ n := hlt.ne
      have hne_swap : i ≠ τ₀.symm (σ n) := by
        intro heq
        have hτi : τ₀ i = σ n := by
          simpa using congrArg τ₀ heq
        rw [hτ₀ i hlt] at hτi
        exact hne_n (σ.injective hτi)
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_n hne_swap, hτ₀ i hlt]
    · simp [Equiv.Perm.mul_apply]

/-- The supremum of `eLorentzPermSum a p w` over all injections `ℕ ↪ ℕ` equals its supremum over
all permutations `Equiv.Perm ℕ`. -/
theorem iSup_embedding_eLorentzPermSum (a : ℕ → ℝ) (p : ℝ) (w : ℕ → ℝ) :
    (⨆ σ : ℕ ↪ ℕ, eLorentzPermSum a p w σ) = ⨆ τ : Equiv.Perm ℕ, eLorentzPermSum a p w τ := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun σ ↦ ?_
    rw [eLorentzPermSum_def, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n ↦ ?_
    obtain ⟨τ, hτ⟩ := exists_perm_eqOn_range σ n
    have hsum : (∑ i ∈ range n, ENNReal.ofReal (|a (σ i)| ^ p * w i)) =
        ∑ i ∈ range n, ENNReal.ofReal (|a (τ i)| ^ p * w i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hτ i (Finset.mem_range.mp hi)]
    rw [hsum]
    exact le_trans (sum_le_tsum (range n))
      (le_iSup (fun τ' : Equiv.Perm ℕ ↦ eLorentzPermSum a p w τ') τ)
  · refine iSup_le fun τ ↦ ?_
    exact le_iSup (fun σ : ℕ ↪ ℕ ↦ eLorentzPermSum a p w σ) τ.toEmbedding

/-- The guarded Lorentz norm equals the supremum over all injections `ℕ ↪ ℕ`. -/
theorem eLorentzNorm_eq_iSup_embedding (a : ℕ → ℝ) (p : ℝ) (w : ℕ → ℝ) :
    eLorentzNorm p w a = (⨆ σ : ℕ ↪ ℕ, eLorentzPermSum a p w σ) ^ (1 / p) := by
  rw [eLorentzNorm_def, iSup_embedding_eLorentzPermSum]

/-- The `p`-th power of `eLorentzNorm p w a` equals the supremum of `eLorentzPermSum` over all
injections `ℕ ↪ ℕ`. -/
theorem eLorentzNorm_rpow_eq_iSup_embedding {p : ℝ} (hp : 0 < p) (w : ℕ → ℝ) (a : ℕ → ℝ) :
    eLorentzNorm p w a ^ p = ⨆ σ : ℕ ↪ ℕ, eLorentzPermSum a p w σ := by
  rw [eLorentzNorm_rpow hp, iSup_embedding_eLorentzPermSum]

/-- Every injection `σ : ℕ ↪ ℕ` satisfies `eLorentzPermSum a p w σ ≤ eLorentzNorm p w a ^ p`. -/
theorem eLorentzPermSum_le_eLorentzNorm_rpow {p : ℝ} (hp : 0 < p) (w : ℕ → ℝ) (a : ℕ → ℝ)
    (σ : ℕ ↪ ℕ) :
    eLorentzPermSum a p w σ ≤ eLorentzNorm p w a ^ p := by
  rw [eLorentzNorm_rpow_eq_iSup_embedding hp]
  exact le_iSup (fun σ' : ℕ ↪ ℕ ↦ eLorentzPermSum a p w σ') σ

/-- When `MemLorentzSeq p w a`, every injection `σ : ℕ ↪ ℕ` yields a summable weighted series. -/
theorem MemLorentzSeq.summable_embedding {p : ℝ} (hp : 0 < p) {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 ≤ w i)
    {a : ℕ → ℝ} (ha : MemLorentzSeq p w a) (σ : ℕ ↪ ℕ) :
    Summable (fun i : ℕ ↦ |a (σ i)| ^ p * w i) := by
  rw [← eLorentzPermSum_lt_top_iff hw σ]
  exact lt_of_le_of_lt (eLorentzPermSum_le_eLorentzNorm_rpow hp w a σ)
    (ENNReal.rpow_lt_top_of_nonneg hp.le ha.ne)

/-- When `MemLorentzSeq p w a`, every injection `σ : ℕ ↪ ℕ` has sum bounded by
`eLorentzNorm p w a ^ p`. -/
theorem MemLorentzSeq.tsum_embedding_le_eLorentzNorm_rpow {p : ℝ} (hp : 0 < p) {w : ℕ → ℝ}
    (hw : ∀ i : ℕ, 0 ≤ w i) {a : ℕ → ℝ} (ha : MemLorentzSeq p w a) (σ : ℕ ↪ ℕ) :
    ENNReal.ofReal (∑' i : ℕ, |a (σ i)| ^ p * w i) ≤ eLorentzNorm p w a ^ p := by
  rw [← eLorentzPermSum_eq_of_summable hw (ha.summable_embedding hp hw σ)]
  exact eLorentzPermSum_le_eLorentzNorm_rpow hp w a σ

namespace LorentzSeq

variable {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}

/-- Every injection `σ : ℕ ↪ ℕ` gives a summable weighted `p`-power series on `LorentzSeq`. -/
theorem summable_embedding (a : LorentzSeq p hp w) (σ : ℕ ↪ ℕ) :
    Summable (fun i : ℕ ↦ |a (σ i)| ^ p * w i) :=
  a.mem_lorentz.summable_embedding (zero_lt_one.trans_le hp) w.nonneg σ

/-- For every injection `σ : ℕ ↪ ℕ`, `∑' i, |a (σ i)| ^ p * w i ≤ ‖a‖ ^ p`. -/
theorem tsum_embedding_le_norm_rpow (a : LorentzSeq p hp w) (σ : ℕ ↪ ℕ) :
    ∑' i : ℕ, |a (σ i)| ^ p * w i ≤ ‖a‖ ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hle : ENNReal.ofReal (∑' i : ℕ, |a (σ i)| ^ p * w i) ≤ ENNReal.ofReal (‖a‖ ^ p) := by
    rw [← eLorentzNorm_rpow_eq_ofReal_norm_rpow a]
    exact a.mem_lorentz.tsum_embedding_le_eLorentzNorm_rpow hp_pos w.nonneg σ
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (norm_nonneg a) p)).mp hle

/-- The `p`-th power of the Lorentz norm equals the supremum over all injections `σ : ℕ ↪ ℕ` of
`∑' i, |a (σ i)| ^ p * w i`. -/
theorem norm_rpow_eq_iSup_embedding (a : LorentzSeq p hp w) :
    ‖a‖ ^ p = ⨆ σ : ℕ ↪ ℕ, ∑' i : ℕ, |a (σ i)| ^ p * w i := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have : Nonempty (ℕ ↪ ℕ) := ⟨Function.Embedding.refl ℕ⟩
  refine (ciSup_eq_of_forall_le_of_forall_lt_exists_gt (a.tsum_embedding_le_norm_rpow)
    fun M hM ↦ ?_).symm
  by_cases hM0 : M < 0
  · exact ⟨Function.Embedding.refl ℕ, hM0.trans_le (tsum_nonneg fun i ↦
      mul_nonneg (by positivity) (w.nonneg i))⟩
  · have hM_nonneg : 0 ≤ M := not_lt.mp hM0
    have ha_pos : 0 < ‖a‖ ^ p := lt_of_le_of_lt hM_nonneg hM
    have hlt : ENNReal.ofReal M < ⨆ σ : ℕ ↪ ℕ, eLorentzPermSum a p w σ := by
      rw [← eLorentzNorm_rpow_eq_iSup_embedding hp_pos, eLorentzNorm_rpow_eq_ofReal_norm_rpow]
      exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr hM
    obtain ⟨σ, hσ⟩ := lt_iSup_iff.mp hlt
    refine ⟨σ, ?_⟩
    rw [eLorentzPermSum_eq_of_summable w.nonneg (a.summable_embedding σ)] at hσ
    by_contra hle
    push Not at hle
    exact hσ.not_ge (ENNReal.ofReal_le_ofReal hle)

/-- The Lorentz norm equals the supremum over all injections `σ : ℕ ↪ ℕ` of
`(∑' i, |a (σ i)| ^ p * w i) ^ (1 / p)`. -/
theorem norm_eq_iSup_embedding (a : LorentzSeq p hp w) :
    ‖a‖ = ⨆ σ : ℕ ↪ ℕ, (∑' i : ℕ, |a (σ i)| ^ p * w i) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have : Nonempty (ℕ ↪ ℕ) := ⟨Function.Embedding.refl ℕ⟩
  refine (ciSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ fun M hM ↦ ?_).symm
  · intro σ
    have hle := a.tsum_embedding_le_norm_rpow σ
    have hle' := Real.rpow_le_rpow (tsum_nonneg fun i ↦ mul_nonneg (by positivity) (w.nonneg i))
      hle (one_div_nonneg.mpr hp_pos.le)
    rwa [← Real.rpow_mul (norm_nonneg a), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hle'
  · by_cases hM0 : M < 0
    · exact ⟨Function.Embedding.refl ℕ, hM0.trans_le (Real.rpow_nonneg
        (tsum_nonneg fun i ↦ mul_nonneg (by positivity) (w.nonneg i)) _)⟩
    · have hM_nonneg : 0 ≤ M := not_lt.mp hM0
      have hM_rpow : M ^ p < ‖a‖ ^ p := Real.rpow_lt_rpow hM_nonneg hM hp_pos
      rw [norm_rpow_eq_iSup_embedding] at hM_rpow
      have hbdd : BddAbove (Set.range fun σ : ℕ ↪ ℕ ↦ ∑' i : ℕ, |a (σ i)| ^ p * w i) :=
        ⟨‖a‖ ^ p, by rintro _ ⟨σ, rfl⟩; exact a.tsum_embedding_le_norm_rpow σ⟩
      obtain ⟨σ, hσ⟩ := (lt_ciSup_iff hbdd).mp hM_rpow
      refine ⟨σ, ?_⟩
      have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hM_nonneg p) hσ (one_div_pos.mpr hp_pos)
      rwa [← Real.rpow_mul hM_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr

/-- Bridge to `Memℓp`: for any injection `σ : ℕ ↪ ℕ`, `lorentzTermSeq a p w σ` lies in `ℓ^p`. -/
theorem memℓp_lorentzTermSeq_embedding (a : LorentzSeq p hp w) (σ : ℕ ↪ ℕ) :
    Memℓp (lorentzTermSeq a p w σ) (ENNReal.ofReal p) :=
  (memℓp_lorentzTermSeq_iff hp w.nonneg σ).mpr (a.summable_embedding σ)

/-- The Lorentz norm equals the supremum over all injections `σ : ℕ ↪ ℕ` of the `ℓ^p`-norms of
`lorentzTermLp a p w σ _`. -/
theorem norm_eq_iSup_embedding_lpNorm (a : LorentzSeq p hp w) :
    ‖a‖ = ⨆ σ : ℕ ↪ ℕ, ‖lorentzTermLp a p w σ (a.memℓp_lorentzTermSeq_embedding σ)‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [norm_eq_iSup_embedding]
  refine iSup_congr fun σ ↦ ?_
  exact (norm_lorentzTermLp_eq hp_pos w.nonneg σ (a.memℓp_lorentzTermSeq_embedding σ)).symm

end LorentzSeq

end Papers.arxiv_2406_09565
