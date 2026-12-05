module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kiwerski, Paweł Kolwicz, "Direct
   sums and abstract Kadets--Klee properties", arXiv:2411.09430,
   https://arxiv.org/abs/2411.09430, DOI: https://doi.org/10.1016/j.bulsci.2025.103587. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Papers.arxiv_2411_09430.DirectSums
public import Papers.arxiv_2411_09430.KotheDual

/-!
# Separability, Köthe Duality, and Duality of `E`-Direct Sums

Equivalence between separability and sequential order continuity for Banach sequence spaces over a
countable index set `Γ`, scalar Köthe duality `E^× ≃ₗᵢ[ℝ] E^*`, and Laustsen's isometric duality
isomorphism `((⨁_{γ ∈ Γ} X_γ)_E)^* ≃ₗᵢ[ℝ] (⨁_{γ ∈ Γ} X_γ^*)_{E^×}` (Proposition 2.d.8 of
`arXiv:2411.09430`).

## Main declarations

- `Papers.«arxiv-2411.09430».isSeqOrderContinuous_of_separableSpace`,
  `separableSpace_of_isSeqOrderContinuous`, `separableSpace_iff_isSeqOrderContinuous`
- `Papers.«arxiv-2411.09430».kotheDualPairing`, `kotheDualPairingLI`, `kotheDualOfStrongDual`,
  `kotheDualEquivStrongDualOfOrderContinuous`, `kotheDualEquivStrongDual`, `toKotheBidual`
- `Papers.«arxiv-2411.09430».summable_abs_apply_dual`, `directSumDualPairing`,
  `directSumDualCoords`, `directSumDualPairingLI`, `directSumDualEquivOfOrderContinuous`,
  `directSumDualEquiv`

## Source correspondence

- `main.tex` §2.b (lines 519--538) and §2.d, Proposition 2.d.8
  (lines 872--940).
-/

public section

namespace Papers.arxiv_2411_09430

open Filter Metric Set TopologicalSpace Topology

/-! ### 1. Separability and Sequential Order Continuity (§2.b, Bennett--Sharpley Thm. 5.5) -/

section SeparabilityOrderContinuity

/-- Every separable Banach sequence space is sequentially order continuous (`main.tex` line 520,
Bennett--Sharpley, Theorem 5.5, p. 27): failure of order continuity produces an uncountable
`ε`-separated family indexed by `Set ℕ`. -/
theorem isSeqOrderContinuous_of_separableSpace {Γ E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)]
    [IsBanachSequenceSpace Γ E] [SeparableSpace E] :
    IsSeqOrderContinuous Γ E := by
  by_contra hnot
  rw [isSeqOrderContinuous_iff] at hnot; push Not at hnot
  obtain ⟨x, u, hnn, hdisj, hdom, hnt⟩ := hnot
  rw [Metric.tendsto_atTop] at hnt; push Not at hnt
  obtain ⟨ε, hε, hbad⟩ := hnt
  have hstep : ∀ N : ℕ, ∃ n ≥ N, ε ≤ ‖u n‖ := fun N ↦ by
    obtain ⟨n, hn, hd⟩ := hbad N
    exact ⟨n, hn, by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hd⟩
  choose step hstep_ge hstep_norm using hstep
  let φ : ℕ → ℕ := Nat.rec (step 0) fun _ prev ↦ step (prev + 1)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hstep_ge (φ k + 1)
  have hφ_norm : ∀ k, ε ≤ ‖u (φ k)‖ := fun k ↦ by
    cases k with | zero => exact hstep_norm 0 | succ k => exact hstep_norm (φ k + 1)
  let v : ℕ → E := fun k ↦ u (φ k)
  have hv_nn : ∀ k γ, 0 ≤ v k γ := fun k γ ↦ isSeqNonneg_iff.mp (hnn (φ k)) γ
  have hv_disj : ∀ {j k}, j ≠ k → ∀ γ, v j γ = 0 ∨ v k γ = 0 := fun hjk ↦
    isSeqDisjoint_iff_eq_zero_or_eq_zero.mp (hdisj (hφ_mono.injective.ne hjk))
  classical
  let f (A : Set ℕ) (γ : Γ) : ℝ := if h : ∃ k ∈ A, v k γ ≠ 0 then v h.choose γ else 0
  have hf_mem : ∀ {A k γ}, k ∈ A → v k γ ≠ 0 → f A γ = v k γ := fun {A k γ} hk hvk ↦ by
    have hex : ∃ j ∈ A, v j γ ≠ 0 := ⟨k, hk, hvk⟩
    dsimp only [f]; simp only [hex, ↓reduceDIte]
    by_contra hne
    exact (hv_disj (fun hEq : hex.choose = k ↦ hne (hEq ▸ rfl)) γ).elim hex.choose_spec.2 hvk
  have hf_notMem : ∀ {A k γ}, k ∉ A → v k γ ≠ 0 → f A γ = 0 := fun {A k γ} hk hvk ↦ by
    have hnex : ¬∃ j ∈ A, v j γ ≠ 0 := by
      rintro ⟨j, hj, hvj⟩
      exact (hv_disj (fun hEq : j = k ↦ hk (hEq ▸ hj)) γ).elim hvj hvk
    dsimp only [f]; simp [hnex]
  have hy_ex : ∀ A : Set ℕ, ∃ y : E, ∀ γ, y γ = f A γ := fun A ↦ by
    obtain ⟨y, hy, _⟩ := IsBanachSequenceSpace.solid x (f A) fun γ ↦ by
      dsimp only [f]; split_ifs with h
      · rw [abs_of_nonneg (hv_nn h.choose γ)]; exact hdom (φ h.choose) γ
      · simp
    exact ⟨y, hy⟩
  choose y hy using hy_ex
  have hsep_one : ∀ {A B : Set ℕ} {k : ℕ}, k ∈ A → k ∉ B → ε ≤ dist (y A) (y B) :=
    fun {A B k} hkA hkB ↦ by
      rw [dist_eq_norm]
      refine (hφ_norm k).trans (norm_le_of_abs_le (Γ := Γ) fun γ ↦ ?_)
      by_cases hvk : v k γ = 0
      · have hu0 : u (φ k) γ = 0 := hvk
        simp [hu0]
      · rw [coe_sub, hy A γ, hy B γ, hf_mem hkA hvk, hf_notMem hkB hvk, sub_zero]
  have hdist : ∀ {A B : Set ℕ}, A ≠ B → ε ≤ dist (y A) (y B) := fun {A B} hAB ↦ by
    rw [ne_eq, Set.ext_iff, not_forall] at hAB
    obtain ⟨k, hk⟩ := hAB
    by_cases hkA : k ∈ A
    · exact hsep_one hkA fun hkB ↦ hk ⟨fun _ ↦ hkB, fun _ ↦ hkA⟩
    · have hkB : k ∈ B := by_contra fun hkB ↦ hk ⟨fun h ↦ (hkA h).elim, fun h ↦ (hkB h).elim⟩
      exact dist_comm (y B) (y A) ▸ hsep_one hkB hkA
  have hpd : (Set.univ : Set (Set ℕ)).PairwiseDisjoint (fun A ↦ Metric.ball (y A) (ε / 2)) :=
    fun A _ B _ hAB ↦ Set.disjoint_left.mpr fun z hzA hzB ↦
      ((dist_triangle_left (y A) (y B) z).trans_lt
        ((add_lt_add (Metric.mem_ball.mp hzA) (Metric.mem_ball.mp hzB)).trans_eq
          (add_halves ε))).not_ge (hdist hAB)
  have hcnt : Countable (Set ℕ) := Set.countable_univ_iff.mp <|
    hpd.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball)
      (fun A _ ↦ ⟨y A, Metric.mem_ball_self (half_pos hε)⟩)
  obtain ⟨g, hg⟩ := @Countable.exists_injective_nat (Set ℕ) hcnt
  exact Function.cantor_injective g hg

/-- Over a countable index set `Γ`, every sequentially order-continuous Banach sequence space is
separable (`main.tex` lines 519--520, Bennett--Sharpley, Theorem 5.5, p. 27). -/
theorem separableSpace_of_isSeqOrderContinuous {Γ E : Type*} [Countable Γ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)]
    [IsBanachSequenceSpace Γ E] (hOC : IsSeqOrderContinuous Γ E) :
    SeparableSpace E := by
  obtain ⟨F, _, _, hF_tendsto⟩ := exists_finset_exhaustion_tendsto_seq (Γ := Γ) (E := E) hOC
  let c : (Σ n : ℕ, ↥(F n) → ℚ) → E := fun ⟨n, q⟩ ↦ ∑ γ : ↥(F n), (q γ : ℝ) • seqSingle Γ E γ.1
  refine ⟨⟨Set.range c, Set.countable_range c, Metric.dense_iff.mpr fun x ε hε ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (hF_tendsto x) (ε / 2) (half_pos hε)
  have htail : dist (seqRestrictCLM Γ E (F n : Set Γ) x) x < ε / 2 := hn n le_rfl
  let M : ℝ := (F n).card + 1
  have hM_pos : 0 < M := by positivity
  have hq_ex : ∀ γ : ↥(F n), ∃ q : ℚ,
      |(q : ℝ) - x γ.1| * ‖seqSingle Γ E γ.1‖ < (ε / 2) / M := fun γ ↦ by
    have hs_pos : 0 < ‖seqSingle Γ E γ.1‖ := norm_seqSingle_pos (Γ := Γ) (E := E) γ.1
    have hδ : 0 < (ε / 2) / (M * ‖seqSingle Γ E γ.1‖) :=
      div_pos (half_pos hε) (mul_pos hM_pos hs_pos)
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (lt_add_of_pos_right (x γ.1) hδ)
    refine ⟨q, ?_⟩
    have habs : |(q : ℝ) - x γ.1| < (ε / 2) / (M * ‖seqSingle Γ E γ.1‖) := by
      rw [abs_lt]; constructor <;> linarith
    calc |(q : ℝ) - x γ.1| * ‖seqSingle Γ E γ.1‖
        < ((ε / 2) / (M * ‖seqSingle Γ E γ.1‖)) * ‖seqSingle Γ E γ.1‖ :=
          mul_lt_mul_of_pos_right habs hs_pos
      _ = (ε / 2) / M := by
          have := hs_pos.ne'
          have := hM_pos.ne'
          field_simp
  choose q hq using hq_ex
  refine ⟨c ⟨n, q⟩, ⟨?_, ⟨⟨n, q⟩, rfl⟩⟩⟩
  rw [Metric.mem_ball]
  have hfin : dist (c ⟨n, q⟩) (seqRestrictCLM Γ E (F n : Set Γ) x) ≤ ε / 2 := by
    rw [dist_eq_norm, seqRestrictCLM_finset_eq_sum,
      ← Finset.sum_coe_sort (F n) (fun γ ↦ x γ • seqSingle Γ E γ), ← Finset.sum_sub_distrib]
    calc ‖∑ γ : ↥(F n), ((q γ : ℝ) • seqSingle Γ E γ.1 - x γ.1 • seqSingle Γ E γ.1)‖
        ≤ ∑ γ : ↥(F n), ‖(q γ : ℝ) • seqSingle Γ E γ.1 - x γ.1 • seqSingle Γ E γ.1‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ : ↥(F n), (ε / 2) / M := Finset.sum_le_sum fun γ _ ↦ by
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]; exact (hq γ).le
      _ = ((F n).card : ℝ) * ((ε / 2) / M) := by simp
      _ ≤ M * ((ε / 2) / M) := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith)
          (div_nonneg (half_pos hε).le hM_pos.le)
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) hM_pos.ne'
  exact (dist_triangle (c ⟨n, q⟩) (seqRestrictCLM Γ E (F n : Set Γ) x) x).trans_lt
    ((add_lt_add_of_le_of_lt hfin htail).trans_eq (add_halves ε))

/-- Over `[Countable Γ]`, a Banach sequence space is separable if and only if it is sequentially
order continuous (`main.tex` lines 519--520, Bennett--Sharpley, Theorem 5.5, p. 27). -/
theorem separableSpace_iff_isSeqOrderContinuous {Γ E : Type*} [Countable Γ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)]
    [IsBanachSequenceSpace Γ E] :
    SeparableSpace E ↔ IsSeqOrderContinuous Γ E :=
  ⟨fun _ ↦ isSeqOrderContinuous_of_separableSpace, separableSpace_of_isSeqOrderContinuous⟩

end SeparabilityOrderContinuity

/-! ### 2. Scalar Köthe Duality and Bidual Embedding (§2.b, Bennett--Sharpley Cor. 4.3) -/

section ScalarKotheDuality

variable {Γ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]

/-- Coordinatewise products `x γ * y γ` are summable for `x : KotheDual Γ E` and `y : E`. -/
theorem KotheDual.summable_mul (x : KotheDual Γ E) (y : E) : Summable (fun γ ↦ x γ * y γ) :=
  (x.summable_abs_mul y).of_abs

/-- Signed Hölder--Rogers bound `|∑' γ, x γ * y γ| ≤ ‖x‖ * ‖y‖`. -/
theorem abs_tsum_mul_le_norm_kotheDual (x : KotheDual Γ E) (y : E) :
    |∑' γ, x γ * y γ| ≤ ‖x‖ * ‖y‖ := by
  have habs : |∑' γ, x γ * y γ| ≤ ∑' γ, |x γ * y γ| := by
    simpa [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (f := fun γ ↦ x γ * y γ) (by simpa using x.summable_abs_mul y)
  exact habs.trans (tsum_abs_mul_le_norm_kotheDual x y)

/-- Canonical continuous linear pairing `KotheDual Γ E →L[ℝ] StrongDual ℝ E` sending `x` to
`y ↦ ∑' γ, x γ * y γ`. -/
noncomputable def kotheDualPairing : KotheDual Γ E →L[ℝ] StrongDual ℝ E :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ ∑' γ, x γ * y γ
          map_add' := fun y₁ y₂ ↦ by
            simp_rw [coe_add, mul_add]
            exact Summable.tsum_add (x.summable_mul y₁) (x.summable_mul y₂)
          map_smul' := fun c y ↦ by
            simp only [coe_smul, RingHom.id_apply, smul_eq_mul]
            rw [← tsum_mul_left]; congr 1; ext γ; ring }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        have hadd : ∀ γ, (x₁ + x₂) γ = x₁ γ + x₂ γ := coe_add x₁ x₂
        change (∑' γ, (x₁ + x₂) γ * y γ) = (∑' γ, x₁ γ * y γ) + ∑' γ, x₂ γ * y γ
        simp_rw [hadd, add_mul]; exact Summable.tsum_add (x₁.summable_mul y) (x₂.summable_mul y)
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        have hsmul : ∀ γ, (c • x) γ = c * x γ := coe_smul c x
        change (∑' γ, (c • x) γ * y γ) = c * ∑' γ, x γ * y γ
        simp_rw [hsmul, mul_assoc]; exact tsum_mul_left }
    1 fun x y ↦ by rw [Real.norm_eq_abs, one_mul]; exact abs_tsum_mul_le_norm_kotheDual x y

@[simp, grind =] theorem kotheDualPairing_apply (x : KotheDual Γ E) (y : E) :
    kotheDualPairing x y = ∑' γ, x γ * y γ := by rfl

/-- Evaluating `kotheDualPairing x` on the unit vector `seqSingle Γ E γ` recovers `x γ`. -/
theorem kotheDualPairing_seqSingle (x : KotheDual Γ E) (γ : Γ) :
    kotheDualPairing x (seqSingle Γ E γ) = x γ := by
  classical
  rw [kotheDualPairing_apply, tsum_eq_single γ]
  exacts [by simp, fun _ hne ↦ by simp [seqSingle_apply, hne]]

private lemma sum_abs_seqSingle_le_norm_dual (f : StrongDual ℝ E) (y : E) (F : Finset Γ) :
    ∑ γ ∈ F, |f (seqSingle Γ E γ) * y γ| ≤ ‖f‖ * ‖y‖ := by
  classical
  let s : Γ → ℝ := fun γ ↦ if 0 ≤ f (seqSingle Γ E γ) * y γ then y γ else -y γ
  let z : E := ∑ γ ∈ F, s γ • seqSingle Γ E γ
  have hz_norm : ‖z‖ ≤ ‖y‖ := norm_le_of_abs_le (Γ := Γ) fun γ' ↦ by
    dsimp only [z]; rw [coe_sum]
    by_cases h : γ' ∈ F
    · rw [Finset.sum_eq_single γ']
      · dsimp only [s]; simp only [coe_smul, seqSingle_apply, ↓reduceIte, mul_one]
        split_ifs <;> simp
      · intro b _ hb; simp [coe_smul, seqSingle_apply, Ne.symm hb]
      · exact fun h' ↦ absurd h h'
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        simp [coe_smul, seqSingle_apply, show γ' ≠ b from fun hEq ↦ h (hEq ▸ hb)]]; simp
  have hfz : f z = ∑ γ ∈ F, |f (seqSingle Γ E γ) * y γ| := by
    dsimp only [z]; rw [map_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [map_smul, smul_eq_mul]; dsimp only [s]; split_ifs with h
    exacts [by rw [abs_of_nonneg h, mul_comm], by push Not at h; rw [abs_of_neg h]; ring]
  rw [← hfz]
  exact (le_abs_self (f z)).trans ((f.le_opNorm z).trans
    (mul_le_mul_of_nonneg_left hz_norm (norm_nonneg f)))

private noncomputable def kotheDualOfStrongDualRaw (f : StrongDual ℝ E) : KotheDual Γ E :=
  ⟨fun γ ↦ f (seqSingle Γ E γ), fun y ↦
    summable_of_sum_le (fun _ ↦ abs_nonneg _) (sum_abs_seqSingle_le_norm_dual f y)⟩

private lemma norm_kotheDualOfStrongDualRaw_le (f : StrongDual ℝ E) :
    ‖kotheDualOfStrongDualRaw f‖ ≤ ‖f‖ := by
  rw [KotheDual.norm_def]; refine csSup_le ⟨0, 0, by simp, by simp [coe_zero (Γ := Γ) (E := E)]⟩ ?_
  rintro r ⟨y, hy, rfl⟩
  exact (((kotheDualOfStrongDualRaw f).summable_abs_mul y).tsum_le_of_sum_le fun F ↦
    sum_abs_seqSingle_le_norm_dual f y F).trans (mul_le_of_le_one_right (norm_nonneg f) hy)

/-- Restriction of `f : StrongDual ℝ E` to unit vectors `seqSingle Γ E γ` as `KotheDual Γ E`. -/
noncomputable def kotheDualOfStrongDual : StrongDual ℝ E →L[ℝ] KotheDual Γ E :=
  ({ toFun := kotheDualOfStrongDualRaw
     map_add' := fun f₁ f₂ ↦ KotheDual.ext (funext fun γ ↦
       (coe_add (kotheDualOfStrongDualRaw f₁) (kotheDualOfStrongDualRaw f₂) γ).symm)
     map_smul' := fun c f ↦ KotheDual.ext (funext fun γ ↦
       (coe_smul c (kotheDualOfStrongDualRaw f) γ).symm) } :
    StrongDual ℝ E →ₗ[ℝ] KotheDual Γ E).mkContinuous 1 fun f ↦ by
      simpa using norm_kotheDualOfStrongDualRaw_le f

@[simp, grind =] theorem kotheDualOfStrongDual_apply (f : StrongDual ℝ E) (γ : Γ) :
    kotheDualOfStrongDual f γ = f (seqSingle Γ E γ) := by rfl
theorem norm_kotheDualOfStrongDual_le (f : StrongDual ℝ E) : ‖kotheDualOfStrongDual f‖ ≤ ‖f‖ :=
  norm_kotheDualOfStrongDualRaw_le f
@[simp, grind =] theorem kotheDualOfStrongDual_kotheDualPairing (x : KotheDual Γ E) :
    kotheDualOfStrongDual (kotheDualPairing x) = x :=
  KotheDual.ext (funext fun γ ↦ kotheDualPairing_seqSingle x γ)

/-- `kotheDualPairing` is unconditionally an isometric linear embedding `E^× →ₗᵢ[ℝ] E^*`. -/
noncomputable def kotheDualPairingLI : KotheDual Γ E →ₗᵢ[ℝ] StrongDual ℝ E where
  toLinearMap := kotheDualPairing.toLinearMap
  norm_map' x := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ by
      rw [Real.norm_eq_abs]; exact abs_tsum_mul_le_norm_kotheDual x y)
    (by simpa using norm_kotheDualOfStrongDual_le (kotheDualPairing x))

@[simp, grind =] theorem kotheDualPairingLI_apply (x : KotheDual Γ E) (y : E) :
    kotheDualPairingLI x y = ∑' γ, x γ * y γ := by rfl

/-- Over `[Countable Γ]`, when `E` is sequentially order continuous, `kotheDualPairing` is an
isometric linear isomorphism `E^× ≃ₗᵢ[ℝ] E^*`. -/
noncomputable def kotheDualEquivStrongDualOfOrderContinuous [Countable Γ]
    (hOC : IsSeqOrderContinuous Γ E) : KotheDual Γ E ≃ₗᵢ[ℝ] StrongDual ℝ E :=
  LinearIsometryEquiv.ofBounds
    { toFun := kotheDualPairing, invFun := kotheDualOfStrongDual,
      map_add' := map_add kotheDualPairing, map_smul' := map_smul kotheDualPairing,
      left_inv := kotheDualOfStrongDual_kotheDualPairing
      right_inv := fun f ↦ ContinuousLinearMap.ext fun y ↦ by
        obtain ⟨F, _, _, hF⟩ := exists_finset_exhaustion_tendsto_seq (Γ := Γ) (E := E) hOC
        let g : StrongDual ℝ E := kotheDualPairing (kotheDualOfStrongDual f)
        have hEq : ∀ n, g (seqRestrictCLM Γ E (F n : Set Γ) y) =
            f (seqRestrictCLM Γ E (F n : Set Γ) y) := fun n ↦ by
          rw [seqRestrictCLM_finset_eq_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; congr 1
          exact kotheDualPairing_seqSingle (kotheDualOfStrongDual f) γ
        exact tendsto_nhds_unique ((g.continuous.tendsto y).comp (hF y))
          (((f.continuous.tendsto y).comp (hF y)).congr fun n ↦ (hEq n).symm) }
    (fun x ↦ (kotheDualPairingLI.norm_map x).le) norm_kotheDualOfStrongDual_le

@[simp, grind =] theorem kotheDualEquivStrongDualOfOrderContinuous_apply [Countable Γ]
    (hOC : IsSeqOrderContinuous Γ E) (x : KotheDual Γ E) :
    kotheDualEquivStrongDualOfOrderContinuous hOC x = kotheDualPairing x := by rfl
@[simp, grind =] theorem kotheDualEquivStrongDualOfOrderContinuous_symm_apply [Countable Γ]
    (hOC : IsSeqOrderContinuous Γ E) (f : StrongDual ℝ E) :
    (kotheDualEquivStrongDualOfOrderContinuous hOC).symm f = kotheDualOfStrongDual f := by rfl

/-- Over `[Countable Γ]`, the Köthe dual `E^×` of a separable Banach sequence space `E` is
naturally isometrically isomorphic to `E^*` (`main.tex` lines 535--536, Bennett--Sharpley,
Corollary 4.3, p. 23). -/
noncomputable def kotheDualEquivStrongDual [Countable Γ] [SeparableSpace E] :
    KotheDual Γ E ≃ₗᵢ[ℝ] StrongDual ℝ E :=
  kotheDualEquivStrongDualOfOrderContinuous isSeqOrderContinuous_of_separableSpace

@[simp, grind =] theorem kotheDualEquivStrongDual_apply [Countable Γ] [SeparableSpace E]
    (x : KotheDual Γ E) : kotheDualEquivStrongDual x = kotheDualPairing x := by rfl
@[simp, grind =] theorem kotheDualEquivStrongDual_symm_apply [Countable Γ] [SeparableSpace E]
    (f : StrongDual ℝ E) : kotheDualEquivStrongDual.symm f = kotheDualOfStrongDual f := by rfl

private def toKotheBidualRaw (y : E) : KotheDual Γ (KotheDual Γ E) :=
  ⟨fun γ ↦ y γ, fun x ↦ (x.summable_abs_mul y).congr fun γ ↦ by
    change |x γ * y γ| = |y γ * x γ|; rw [mul_comm]⟩

private lemma norm_toKotheBidualRaw_le (y : E) : ‖toKotheBidualRaw y‖ ≤ ‖y‖ := by
  rw [KotheDual.norm_def]
  refine csSup_le ⟨0, 0, by simp, by simp [coe_zero (Γ := Γ) (E := KotheDual Γ E)]⟩ ?_
  rintro r ⟨x, hx, rfl⟩
  have hcomm : (∑' γ, |(toKotheBidualRaw y).toFun γ * (x : KotheDual Γ E) γ|) =
      ∑' γ, |x γ * y γ| := tsum_congr fun γ ↦ by change |y γ * x γ| = |x γ * y γ|; rw [mul_comm]
  exact (le_of_eq hcomm).trans
    ((tsum_abs_mul_le_norm_kotheDual x y).trans (mul_le_of_le_one_left (norm_nonneg y) hx))

/-- Canonical contractive linear embedding `E →L[ℝ] E^{××}` into the Köthe bidual (`main.tex`
line 531). -/
noncomputable def toKotheBidual : E →L[ℝ] KotheDual Γ (KotheDual Γ E) :=
  ({ toFun := toKotheBidualRaw
     map_add' := fun y₁ y₂ ↦ KotheDual.ext (funext fun γ ↦
       (coe_add y₁ y₂ γ).trans (coe_add (toKotheBidualRaw y₁) (toKotheBidualRaw y₂) γ).symm)
     map_smul' := fun c y ↦ KotheDual.ext (funext fun γ ↦
       (coe_smul c y γ).trans (coe_smul c (toKotheBidualRaw y) γ).symm) } :
    E →ₗ[ℝ] KotheDual Γ (KotheDual Γ E)).mkContinuous 1 fun y ↦ by
      simpa using norm_toKotheBidualRaw_le y

@[simp, grind =] theorem toKotheBidual_apply (y : E) (γ : Γ) : toKotheBidual y γ = y γ := by rfl
theorem norm_toKotheBidual_le (y : E) : ‖toKotheBidual y‖ ≤ ‖y‖ := norm_toKotheBidualRaw_le y
theorem toKotheBidual_injective : Function.Injective (toKotheBidual (Γ := Γ) (E := E)) :=
  fun y₁ y₂ h ↦ IsBanachSequenceSpace.ext (Γ := Γ) y₁ y₂ fun γ ↦ congrArg (fun z ↦ z γ) h

end ScalarKotheDuality

/-! ### 3. Laustsen's Pairing and Duality of `E`-Direct Sums (§2.d, Proposition 2.d.8) -/

section DirectSumDuality

variable {Γ E : Type*} {X : Γ → Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
  [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)]

/-- Absolute summability of fiberwise dual pairings `∑_{γ ∈ Γ} |⟨φ_γ, x_γ⟩|` for `x ∈ (⨁ X_γ)_E`
and `φ ∈ (⨁ X_γ^*)_{E^×}` (`main.tex` lines 875--881). -/
theorem summable_abs_apply_dual (x : DirectSumSeq Γ E X)
    (φ : DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ))) :
    Summable (fun γ ↦ |φ γ (x γ)|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun γ ↦ by
      have hpφ : (normProfile φ : KotheDual Γ E) γ = ‖φ γ‖ := normProfile_apply φ γ
      have hpx : normProfile x γ = ‖x γ‖ := normProfile_apply x γ
      calc |φ γ (x γ)| ≤ ‖φ γ‖ * ‖x γ‖ := (φ γ).le_opNorm (x γ)
        _ = |(normProfile φ : KotheDual Γ E) γ * normProfile x γ| := by
            rw [hpφ, hpx, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))])
    ((normProfile φ).summable_abs_mul (normProfile x))

/-- Fiberwise dual pairings `φ_γ (x_γ)` are summable (`main.tex` line 884). -/
theorem summable_apply_dual (x : DirectSumSeq Γ E X)
    (φ : DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ))) :
    Summable (fun γ ↦ φ γ (x γ)) :=
  (summable_abs_apply_dual x φ).of_abs

/-- Hölder--Rogers inequality `∑' γ, |φ γ (x γ)| ≤ ‖x‖ * ‖φ‖` for `E`-direct sums (`main.tex`
lines 876--882). -/
theorem tsum_abs_apply_dual_le (x : DirectSumSeq Γ E X)
    (φ : DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ))) :
    ∑' γ, |φ γ (x γ)| ≤ ‖x‖ * ‖φ‖ := by
  calc ∑' γ, |φ γ (x γ)|
      ≤ ∑' γ, |(normProfile φ) γ * (normProfile x) γ| :=
        Summable.tsum_le_tsum
          (fun γ ↦ by
            have hpφ : (normProfile φ : KotheDual Γ E) γ = ‖φ γ‖ := normProfile_apply φ γ
            have hpx : normProfile x γ = ‖x γ‖ := normProfile_apply x γ
            change |φ γ (x γ)| ≤ |(normProfile φ : KotheDual Γ E) γ * normProfile x γ|
            rw [hpφ, hpx, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            exact (φ γ).le_opNorm (x γ))
          (summable_abs_apply_dual x φ) ((normProfile φ).summable_abs_mul (normProfile x))
    _ ≤ ‖normProfile φ‖ * ‖normProfile x‖ :=
        tsum_abs_mul_le_norm_kotheDual (normProfile φ) (normProfile x)
    _ = ‖x‖ * ‖φ‖ := by rw [norm_normProfile, norm_normProfile, mul_comm]

private lemma abs_tsum_apply_dual_le (x : DirectSumSeq Γ E X)
    (φ : DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ))) :
    |∑' γ, φ γ (x γ)| ≤ ‖φ‖ * ‖x‖ := by
  have habs : |∑' γ, φ γ (x γ)| ≤ ∑' γ, |φ γ (x γ)| := by
    simpa [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (f := fun γ ↦ φ γ (x γ)) (by simpa using summable_abs_apply_dual x φ)
  exact (habs.trans (tsum_abs_apply_dual_le x φ)).trans_eq (mul_comm _ _)

/-- Laustsen's continuous linear dual-pairing operator
`Υ : (⨁_{γ ∈ Γ} X_γ^*)_{E^×} →L[ℝ] ((⨁_{γ ∈ Γ} X_γ)_E)^*` (`main.tex` lines 883--887). -/
noncomputable def directSumDualPairing :
    DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ)) →L[ℝ]
      StrongDual ℝ (DirectSumSeq Γ E X) :=
  LinearMap.mkContinuous₂
    { toFun := fun φ ↦
        { toFun := fun x ↦ ∑' γ, φ γ (x γ)
          map_add' := fun x₁ x₂ ↦ by
            simp_rw [DirectSumSeq.add_apply, map_add]
            exact Summable.tsum_add (summable_apply_dual x₁ φ) (summable_apply_dual x₂ φ)
          map_smul' := fun c x ↦ by
            simp only [DirectSumSeq.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul]
            exact tsum_mul_left }
      map_add' := fun φ₁ φ₂ ↦ LinearMap.ext fun x ↦ by
        have hadd : ∀ γ, (φ₁ + φ₂) γ (x γ) = φ₁ γ (x γ) + φ₂ γ (x γ) := fun γ ↦ by
          rw [DirectSumSeq.add_apply]; rfl
        change (∑' γ, (φ₁ + φ₂) γ (x γ)) = (∑' γ, φ₁ γ (x γ)) + ∑' γ, φ₂ γ (x γ)
        simp_rw [hadd]
        exact Summable.tsum_add (summable_apply_dual x φ₁) (summable_apply_dual x φ₂)
      map_smul' := fun c φ ↦ LinearMap.ext fun x ↦ by
        have hsmul : ∀ γ, (c • φ) γ (x γ) = c * φ γ (x γ) := fun γ ↦ by
          rw [DirectSumSeq.smul_apply]; rfl
        change (∑' γ, (c • φ) γ (x γ)) = c * ∑' γ, φ γ (x γ)
        simp_rw [hsmul]
        exact tsum_mul_left }
    1 fun φ x ↦ by rw [Real.norm_eq_abs, one_mul]; exact abs_tsum_apply_dual_le x φ

@[simp, grind =] theorem directSumDualPairing_apply
    (φ : DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ))) (x : DirectSumSeq Γ E X) :
    directSumDualPairing φ x = ∑' γ, φ γ (x γ) := by rfl

@[simp, grind =] theorem directSumDualPairing_comp_coordEmbed
    (φ : DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ))) (γ : Γ) :
    (directSumDualPairing φ).comp (coordEmbed γ) = φ γ := by
  classical
  ext v
  simp only [ContinuousLinearMap.comp_apply, directSumDualPairing_apply, coordEmbed_apply]
  rw [tsum_eq_single γ]
  · simp
  · intro γ' hne; simp [hne]

theorem norm_directSumDualPairing_le
    (φ : DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ))) :
    ‖directSumDualPairing φ‖ ≤ ‖φ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun x ↦ by
    rw [Real.norm_eq_abs]; exact abs_tsum_apply_dual_le x φ

private lemma exists_unit_vector_near_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : StrongDual ℝ V) {δ : ℝ} (hδ : 0 < δ) : ∃ v : V, ‖v‖ ≤ 1 ∧ ‖g‖ - δ ≤ g v := by
  by_contra h; push Not at h
  have hle_abs : ∀ v : V, ‖v‖ ≤ 1 → |g v| ≤ max (‖g‖ - δ) 0 := fun v hv ↦ by
    have hpos : g v < ‖g‖ - δ := h v hv
    have hneg : -g v < ‖g‖ - δ := by simpa using h (-v) (by simpa using hv)
    exact (abs_lt.mpr ⟨by linarith, hpos⟩).le.trans (le_max_left _ _)
  have hop : ‖g‖ ≤ max (‖g‖ - δ) 0 :=
    ContinuousLinearMap.opNorm_le_bound' g (le_max_right _ _) fun v hv0 ↦ by
      have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      have h1 := hle_abs (‖v‖⁻¹ • v) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv0])
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hv_pos),
        inv_mul_le_iff₀ hv_pos, mul_comm] at h1
      rwa [Real.norm_eq_abs]
  rcases max_cases (‖g‖ - δ) 0 with ⟨hm, _⟩ | ⟨hm, _⟩
  · linarith
  · have hg0 : ‖g‖ = 0 := le_antisymm (hop.trans_eq hm) (norm_nonneg g)
    have h0 := h 0 (by simp); simp [hg0] at h0; linarith

private lemma sum_norm_comp_coordEmbed_mul_le (xStar : StrongDual ℝ (DirectSumSeq Γ E X))
    (y : E) (F : Finset Γ) :
    ∑ γ ∈ F, |‖xStar.comp (coordEmbed (E := E) (X := X) γ)‖ * y γ| ≤ ‖xStar‖ * ‖y‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  classical
  let g : ∀ γ, StrongDual ℝ (X γ) := fun γ ↦ xStar.comp (coordEmbed (E := E) (X := X) γ)
  let M : ℝ := (F.card : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  let δ : Γ → ℝ := fun γ ↦ ε / (M * (|y γ| + 1))
  have hδ_pos : ∀ γ, 0 < δ γ := fun γ ↦ div_pos hε (mul_pos hM_pos (by positivity))
  choose f hf_norm hf_val using fun γ ↦ exists_unit_vector_near_norm (g γ) (hδ_pos γ)
  let z : DirectSumSeq Γ E X := ∑ γ ∈ F, coordEmbed (E := E) (X := X) γ (|y γ| • f γ)
  have hz_norm : ‖z‖ ≤ ‖y‖ := by
    rw [DirectSumSeq.norm_def]; refine norm_le_of_abs_le (Γ := Γ) fun γ' ↦ ?_
    rw [normProfile_apply, abs_of_nonneg (norm_nonneg _), DirectSumSeq.sum_apply]
    by_cases h : γ' ∈ F
    · rw [Finset.sum_eq_single γ']
      · rw [coordEmbed_apply]; simp only [↓reduceDIte, norm_smul, Real.norm_eq_abs, abs_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hf_norm γ')
      · intro b _ hb; simp [coordEmbed_apply, Ne.symm hb]
      · exact fun h' ↦ absurd h h'
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        simp [coordEmbed_apply, show γ' ≠ b from fun hEq ↦ h (hEq ▸ hb)]]; simp
  have hxStar_z : xStar z = ∑ γ ∈ F, |y γ| * g γ (f γ) := by
    dsimp only [z]; rw [map_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    change (g γ) (|y γ| • f γ) = |y γ| * g γ (f γ); rw [map_smul, smul_eq_mul]
  have hterm : ∀ γ ∈ F, |‖g γ‖ * y γ| - ε / M ≤ |y γ| * g γ (f γ) := fun γ _ ↦ by
    have hpos_y : 0 < |y γ| + 1 := by positivity
    have hδy : δ γ * |y γ| ≤ ε / M :=
      calc δ γ * |y γ|
          ≤ δ γ * (|y γ| + 1) := mul_le_mul_of_nonneg_left (by linarith) (hδ_pos γ).le
        _ = ε / M := by
            dsimp only [δ]; have := hpos_y.ne'; have := hM_pos.ne'; field_simp
    have hmul : (‖g γ‖ - δ γ) * |y γ| ≤ g γ (f γ) * |y γ| :=
      mul_le_mul_of_nonneg_right (hf_val γ) (abs_nonneg _)
    rw [abs_mul, abs_of_nonneg (norm_nonneg (g γ))]; linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hxStar_z] at hsum
  have hcard : (F.card : ℝ) * (ε / M) ≤ ε :=
    calc (F.card : ℝ) * (ε / M)
        ≤ M * (ε / M) := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith)
            (div_nonneg hε.le hM_pos.le)
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  have hbound : xStar z ≤ ‖xStar‖ * ‖y‖ :=
    (le_abs_self _).trans ((xStar.le_opNorm z).trans
      (mul_le_mul_of_nonneg_left hz_norm (norm_nonneg xStar)))
  linarith

private noncomputable def directSumDualCoordsRaw (xStar : StrongDual ℝ (DirectSumSeq Γ E X)) :
    DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ)) :=
  ⟨fun γ ↦ xStar.comp (coordEmbed (E := E) (X := X) γ),
   ⟨⟨fun γ ↦ ‖xStar.comp (coordEmbed (E := E) (X := X) γ)‖, fun y ↦
       summable_of_sum_le (fun _ ↦ abs_nonneg _) (sum_norm_comp_coordEmbed_mul_le xStar y)⟩,
     fun _ ↦ rfl⟩⟩

private lemma norm_directSumDualCoordsRaw_le (xStar : StrongDual ℝ (DirectSumSeq Γ E X)) :
    ‖directSumDualCoordsRaw xStar‖ ≤ ‖xStar‖ := by
  rw [DirectSumSeq.norm_def, KotheDual.norm_def]
  refine csSup_le ⟨0, 0, by simp, by simp [coe_zero (Γ := Γ) (E := E)]⟩ ?_
  rintro r ⟨y, hy, rfl⟩
  have hp : ∀ γ, (normProfile (directSumDualCoordsRaw xStar) : KotheDual Γ E) γ =
      ‖xStar.comp (coordEmbed (E := E) (X := X) γ)‖ :=
    fun γ ↦ normProfile_apply (directSumDualCoordsRaw xStar) γ
  have hcongr : (∑' γ, |(normProfile (directSumDualCoordsRaw xStar)).toFun γ * y γ|) =
      ∑' γ, |‖xStar.comp (coordEmbed (E := E) (X := X) γ)‖ * y γ| :=
    tsum_congr fun γ ↦ by rw [hp γ]
  refine (le_of_eq hcongr).trans ?_
  have hsum : Summable (fun γ ↦ |‖xStar.comp (coordEmbed (E := E) (X := X) γ)‖ * y γ|) :=
    summable_of_sum_le (fun _ ↦ abs_nonneg _) (sum_norm_comp_coordEmbed_mul_le xStar y)
  exact (hsum.tsum_le_of_sum_le fun F ↦ sum_norm_comp_coordEmbed_mul_le xStar y F).trans
    (mul_le_of_le_one_right (norm_nonneg xStar) hy)

/-- Contractive linear extraction of fiberwise dual coordinates
`x^* ↦ (γ ↦ x^* ∘ j_γ) ∈ (⨁_{γ ∈ Γ} X_γ^*)_{E^×}` (`main.tex` lines 911--938). -/
noncomputable def directSumDualCoords :
    StrongDual ℝ (DirectSumSeq Γ E X) →L[ℝ]
      DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ)) :=
  ({ toFun := directSumDualCoordsRaw
     map_add' := fun x₁ x₂ ↦ DirectSumSeq.ext (funext fun γ ↦ by
       change (x₁ + x₂).comp (coordEmbed γ) =
         (directSumDualCoordsRaw x₁ + directSumDualCoordsRaw x₂) γ
       rw [DirectSumSeq.add_apply]; rfl)
     map_smul' := fun c x ↦ DirectSumSeq.ext (funext fun γ ↦ by
       change (c • x).comp (coordEmbed γ) = (c • directSumDualCoordsRaw x) γ
       rw [DirectSumSeq.smul_apply]; rfl) } :
    StrongDual ℝ (DirectSumSeq Γ E X) →ₗ[ℝ]
      DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ))).mkContinuous
    1 fun xStar ↦ by simpa using norm_directSumDualCoordsRaw_le xStar

@[simp, grind =] theorem directSumDualCoords_apply
    (xStar : StrongDual ℝ (DirectSumSeq Γ E X)) (γ : Γ) :
    directSumDualCoords xStar γ = xStar.comp (coordEmbed γ) := by rfl
theorem norm_directSumDualCoords_le (xStar : StrongDual ℝ (DirectSumSeq Γ E X)) :
    ‖directSumDualCoords xStar‖ ≤ ‖xStar‖ := norm_directSumDualCoordsRaw_le xStar
@[simp, grind =] theorem directSumDualCoords_directSumDualPairing
    (φ : DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ))) :
    directSumDualCoords (directSumDualPairing φ) = φ :=
  DirectSumSeq.ext (funext fun γ ↦ directSumDualPairing_comp_coordEmbed φ γ)

/-- Laustsen's dual-pairing operator `Υ` is unconditionally an isometric linear embedding
`(⨁_{γ ∈ Γ} X_γ^*)_{E^×} →ₗᵢ[ℝ] ((⨁_{γ ∈ Γ} X_γ)_E)^*` (`main.tex` lines 883--887). -/
noncomputable def directSumDualPairingLI :
    DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ)) →ₗᵢ[ℝ]
      StrongDual ℝ (DirectSumSeq Γ E X) where
  toLinearMap := directSumDualPairing.toLinearMap
  norm_map' φ := le_antisymm (norm_directSumDualPairing_le φ) <| by
    simpa using norm_directSumDualCoords_le (directSumDualPairing φ)

@[simp, grind =] theorem directSumDualPairingLI_apply
    (φ : DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ))) (x : DirectSumSeq Γ E X) :
    directSumDualPairingLI φ x = ∑' γ, φ γ (x γ) := by rfl

/-- Proposition 2.d.8 under sequential order continuity (`main.tex` lines 890--940): over
`[Countable Γ]`, when `E` is sequentially order continuous, Laustsen's pairing is an isometric
linear isomorphism `(⨁_{γ ∈ Γ} X_γ^*)_{E^×} ≃ₗᵢ[ℝ] ((⨁_{γ ∈ Γ} X_γ)_E)^*`. -/
noncomputable def directSumDualEquivOfOrderContinuous [Countable Γ]
    (hOC : IsSeqOrderContinuous Γ E) :
    DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ)) ≃ₗᵢ[ℝ]
      StrongDual ℝ (DirectSumSeq Γ E X) :=
  LinearIsometryEquiv.ofBounds
    { toFun := directSumDualPairing, invFun := directSumDualCoords,
      map_add' := map_add directSumDualPairing, map_smul' := map_smul directSumDualPairing,
      left_inv := directSumDualCoords_directSumDualPairing
      right_inv := fun xStar ↦ ContinuousLinearMap.ext fun x ↦ by
        obtain ⟨F, _, _, hF⟩ :=
          exists_finset_exhaustion_tendsto_directSumSeq (E := E) (X := X) hOC
        let yStar : StrongDual ℝ (DirectSumSeq Γ E X) :=
          directSumDualPairing (directSumDualCoords xStar)
        have hEq : ∀ n, yStar (directSumRestrictCLM (F n : Set Γ) x) =
            xStar (directSumRestrictCLM (F n : Set Γ) x) := fun n ↦ by
          rw [directSumRestrictCLM_finset_eq_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          change (yStar.comp (coordEmbed γ)) (x γ) = (xStar.comp (coordEmbed γ)) (x γ)
          simp [yStar]
        exact tendsto_nhds_unique ((yStar.continuous.tendsto x).comp (hF x))
          (((xStar.continuous.tendsto x).comp (hF x)).congr fun n ↦ (hEq n).symm) }
    norm_directSumDualPairing_le norm_directSumDualCoords_le

@[simp, grind =] theorem directSumDualEquivOfOrderContinuous_apply [Countable Γ]
    (hOC : IsSeqOrderContinuous Γ E)
    (φ : DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ))) :
    directSumDualEquivOfOrderContinuous hOC φ = directSumDualPairing φ := by rfl
@[simp, grind =] theorem directSumDualEquivOfOrderContinuous_symm_apply [Countable Γ]
    (hOC : IsSeqOrderContinuous Γ E) (xStar : StrongDual ℝ (DirectSumSeq Γ E X)) :
    (directSumDualEquivOfOrderContinuous hOC).symm xStar = directSumDualCoords xStar := by rfl

/-- **Proposition 2.d.8** (*Duality of direct sums*, `main.tex` lines 890--940): over
`[Countable Γ]`, if `E` is a separable Banach sequence space on `Γ`, then the topological dual of
`(⨁_{γ ∈ Γ} X_γ)_E` is naturally isometrically isomorphic to `(⨁_{γ ∈ Γ} X_γ^*)_{E^×}` via
`directSumDualPairing` / `directSumDualCoords`. -/
noncomputable def directSumDualEquiv [Countable Γ] [SeparableSpace E] :
    DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ)) ≃ₗᵢ[ℝ]
      StrongDual ℝ (DirectSumSeq Γ E X) :=
  directSumDualEquivOfOrderContinuous isSeqOrderContinuous_of_separableSpace

@[simp, grind =] theorem directSumDualEquiv_apply [Countable Γ] [SeparableSpace E]
    (φ : DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ StrongDual ℝ (X γ))) :
    directSumDualEquiv φ = directSumDualPairing φ := by rfl
@[simp, grind =] theorem directSumDualEquiv_symm_apply [Countable Γ] [SeparableSpace E]
    (xStar : StrongDual ℝ (DirectSumSeq Γ E X)) :
    directSumDualEquiv.symm xStar = directSumDualCoords xStar := by rfl

end DirectSumDuality

end Papers.arxiv_2411_09430
