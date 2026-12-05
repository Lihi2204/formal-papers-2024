module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleh Lopushansky, "Some exact constants for
   bilateral approximations in quasi-normed groups", arXiv:2405.09775,
   https://arxiv.org/abs/2405.09775. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09775.Basic
public import Papers.arxiv_2405_09775.LebesgueLorentz
public import PaperLib.Analysis.Fourier.ExponentialTypeLp
public import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Exponential-Type Entire Functions and Bilateral Bounds on `ℝ^d`

This module formalizes the first part of Section 4, Example 1 of Oleh Lopushansky's paper
(`arXiv:2405.09775v1`, `oll2024.tex` lines 749–772; see `ExamplesFourierBesov.lean` for the
classic Besov scale coincidence `B_{p,τ}^s(ℝ^d)` at `L773–778` across all `0 < τ ≤ ∞`):

* **Exponential-type entire functions on `ℝ^d` (`ℰ_p(ℝ^d)`)**:
  - Band-limited subspaces `expTypeBandSubgroup d p t` and their union `expTypeSubgroup d p` inside
    `Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))`, bundled as `ExpTypeSpace d p` with
    band-radius quasi-norm `expTypeRadius` (`NormedSpace.IsQuasiNormedGroup (ExpTypeSpace d p) 1`
    for `0 < d`, `1 ≤ p < ∞`).
  - Non-homogeneity of the printed formula `‖g‖_{L^p} + expTypeRadius g` (`oll2024.tex` L762),
    plus an explicit witness with `0 < expTypeRadius g` (`exists_expTypeRadius_pos`).
  - The separated couple `expTypeLpCouple`, exact `E`-functional characterization
    `eFunctional_expTypeLpCouple_eq`, and bilateral Bernstein–Jackson bounds `bilateral_expTypeLp`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2405_09775

open Filter Function MeasureTheory Set Topology
open scoped ComplexInnerProductSpace ENNReal FourierTransform SchwartzMap

/-! ### 1. Example 1: Exponential-Type Entire Functions and Classic Besov Scales -/

section Example1ExponentialType

/-- Euclidean space `ℝ^d` used in Example 1. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

private lemma exists_pos_gap_compl_closedBall {d : ℕ} {S : Set (Euc d)} (hS : IsClosed S)
    {R₀ : ℝ} (hsub : S ⊆ (Metric.closedBall (0 : Euc d) R₀)ᶜ) :
    ∃ δ : ℝ, 0 < δ ∧ S ⊆ (Metric.closedBall (0 : Euc d) (R₀ + δ))ᶜ := by
  by_contra! h
  have hex : ∀ n : ℕ, ∃ ξ ∈ S, ξ ∈ Metric.closedBall (0 : Euc d) (R₀ + ((n : ℝ) + 1)⁻¹) := by
    intro n
    obtain ⟨ξ, hξS, hξn⟩ := Set.not_subset.mp (h ((n : ℝ) + 1)⁻¹ (by positivity))
    exact ⟨ξ, hξS, Set.notMem_compl_iff.mp hξn⟩
  choose ξ hξS hξB using hex
  have hξ_cpt : ∀ n : ℕ, ξ n ∈ Metric.closedBall (0 : Euc d) (R₀ + 1) := fun n ↦ by
    refine Metric.closedBall_subset_closedBall ?_ (hξB n)
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  obtain ⟨ξ₀, -, k, hk_mono, hk_lim⟩ :=
    (isCompact_closedBall (0 : Euc d) (R₀ + 1)).tendsto_subseq hξ_cpt
  have hξ₀S : ξ₀ ∈ S := hS.mem_of_tendsto hk_lim (.of_forall fun n ↦ hξS (k n))
  have hdist_lim : Tendsto (fun n : ℕ ↦ dist (ξ (k n)) 0) atTop (𝓝 (dist ξ₀ 0)) :=
    hk_lim.dist tendsto_const_nhds
  have hrad_lim : Tendsto (fun n : ℕ ↦ R₀ + ((k n : ℝ) + 1)⁻¹) atTop (𝓝 (R₀ + 0)) := by
    refine tendsto_const_nhds.add ?_
    exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun m ↦ one_div _).comp
      hk_mono.tendsto_atTop
  have hle : dist ξ₀ 0 ≤ R₀ + 0 :=
    le_of_tendsto_of_tendsto hdist_lim hrad_lim
      (.of_forall fun n ↦ Metric.mem_closedBall.mp (hξB (k n)))
  exact hsub hξ₀S (Metric.mem_closedBall.mpr (by linarith))

/-- Subgroup of `Lp ℂ p (volume : Measure (Euc d))` consisting of functions agreeing almost
everywhere with an entire function on `Fin d → ℂ` of Euclidean exponential type at most `t`. -/
def expTypeBandSubgroup (d : ℕ) (p : ℝ≥0∞) (t : ℝ) :
    AddSubgroup (Lp ℂ p (volume : Measure (Euc d))) where
  carrier := {f | ∃ G : (Fin d → ℂ) → ℂ, Complex.HasExpTypeOnBand t G ∧
    ∀ᵐ x : Euc d ∂volume, f x = G (fun j ↦ (x j : ℂ))}
  zero_mem' := by
    refine ⟨0, Complex.HasExpTypeOnBand.zero t, ?_⟩
    filter_upwards [Lp.coeFn_zero ℂ p (volume : Measure (Euc d))] with x hx
    rw [hx]; rfl
  add_mem' := by
    rintro f g ⟨G₁, hG₁, hf₁⟩ ⟨G₂, hG₂, hg₂⟩
    refine ⟨G₁ + G₂, ?_, ?_⟩
    · simpa only [max_self] using hG₁.add hG₂
    · filter_upwards [Lp.coeFn_add f g, hf₁, hg₂] with x hadd hx₁ hx₂
      rw [hadd, Pi.add_apply, hx₁, hx₂]; rfl
  neg_mem' := by
    rintro f ⟨G, hG, hf⟩
    refine ⟨-G, hG.neg, ?_⟩
    filter_upwards [Lp.coeFn_neg f, hf] with x hneg hx
    rw [hneg, Pi.neg_apply, hx]; rfl

theorem mem_expTypeBandSubgroup_iff {d : ℕ} {p : ℝ≥0∞} {t : ℝ}
    {f : Lp ℂ p (volume : Measure (Euc d))} :
    f ∈ expTypeBandSubgroup d p t ↔ ∃ G : (Fin d → ℂ) → ℂ, Complex.HasExpTypeOnBand t G ∧
      ∀ᵐ x : Euc d ∂volume, f x = G (fun j ↦ (x j : ℂ)) := Iff.rfl

theorem expTypeBandSubgroup_mono {d : ℕ} {p : ℝ≥0∞} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    expTypeBandSubgroup d p t₁ ≤ expTypeBandSubgroup d p t₂ := by
  rintro f ⟨G, hG, hf⟩
  exact ⟨G, hG.mono ht, hf⟩

theorem smul_mem_expTypeBandSubgroup {d : ℕ} {p : ℝ≥0∞} {t : ℝ} (c : ℂ)
    {f : Lp ℂ p (volume : Measure (Euc d))} (hf : f ∈ expTypeBandSubgroup d p t) :
    c • f ∈ expTypeBandSubgroup d p t := by
  obtain ⟨G, hG, hfg⟩ := hf
  refine ⟨c • G, hG.smul c, ?_⟩
  filter_upwards [Lp.coeFn_smul c f, hfg] with x hsmul hx
  rw [hsmul, Pi.smul_apply, hx]; rfl

/-- Subgroup of `Lp ℂ p (volume : Measure (Euc d))` of all functions agreeing almost everywhere
with an entire function of some finite exponential type `t ≥ 0`. -/
def expTypeSubgroup (d : ℕ) (p : ℝ≥0∞) : AddSubgroup (Lp ℂ p (volume : Measure (Euc d))) where
  carrier := {f | ∃ t : ℝ, 0 ≤ t ∧ f ∈ expTypeBandSubgroup d p t}
  zero_mem' := ⟨0, le_rfl, (expTypeBandSubgroup d p 0).zero_mem⟩
  add_mem' := by
    rintro f g ⟨t₁, ht₁, hf⟩ ⟨t₂, ht₂, hg⟩
    refine ⟨max t₁ t₂, le_max_of_le_left ht₁, (expTypeBandSubgroup d p (max t₁ t₂)).add_mem
      (expTypeBandSubgroup_mono (le_max_left t₁ t₂) hf)
      (expTypeBandSubgroup_mono (le_max_right t₁ t₂) hg)⟩
  neg_mem' := by
    rintro f ⟨t, ht, hf⟩
    exact ⟨t, ht, (expTypeBandSubgroup d p t).neg_mem hf⟩

theorem mem_expTypeSubgroup_iff {d : ℕ} {p : ℝ≥0∞} {f : Lp ℂ p (volume : Measure (Euc d))} :
    f ∈ expTypeSubgroup d p ↔ ∃ t : ℝ, 0 ≤ t ∧ f ∈ expTypeBandSubgroup d p t := Iff.rfl

theorem smul_mem_expTypeSubgroup {d : ℕ} {p : ℝ≥0∞} (c : ℂ)
    {f : Lp ℂ p (volume : Measure (Euc d))} (hf : f ∈ expTypeSubgroup d p) :
    c • f ∈ expTypeSubgroup d p := by
  obtain ⟨t, ht, hft⟩ := hf
  exact ⟨t, ht, smul_mem_expTypeBandSubgroup c hft⟩

/-- The space `ℰ_p(ℝ^d)` of `L^p(ℝ^d)` functions extending almost everywhere to an entire
function on `ℂ^d` of finite exponential type, equipped with the band-radius quasi-norm. -/
@[ext]
structure ExpTypeSpace (d : ℕ) (p : ℝ≥0∞) where
  /-- Underlying `L^p(ℝ^d)` function. -/
  toLp : Lp ℂ p (volume : Measure (Euc d))
  /-- Membership in `expTypeSubgroup d p`. -/
  mem : toLp ∈ expTypeSubgroup d p

namespace ExpTypeSpace

variable {d : ℕ} {p : ℝ≥0∞}

instance : Zero (ExpTypeSpace d p) := ⟨⟨0, (expTypeSubgroup d p).zero_mem⟩⟩
@[simp] theorem toLp_zero : (0 : ExpTypeSpace d p).toLp = 0 := by rfl

instance : Add (ExpTypeSpace d p) :=
  ⟨fun f g ↦ ⟨f.toLp + g.toLp, (expTypeSubgroup d p).add_mem f.mem g.mem⟩⟩
@[simp] theorem toLp_add (f g : ExpTypeSpace d p) : (f + g).toLp = f.toLp + g.toLp := by rfl

instance : Neg (ExpTypeSpace d p) := ⟨fun f ↦ ⟨-f.toLp, (expTypeSubgroup d p).neg_mem f.mem⟩⟩
@[simp] theorem toLp_neg (f : ExpTypeSpace d p) : (-f).toLp = -f.toLp := by rfl

instance : Sub (ExpTypeSpace d p) :=
  ⟨fun f g ↦ ⟨f.toLp - g.toLp, (expTypeSubgroup d p).sub_mem f.mem g.mem⟩⟩
@[simp] theorem toLp_sub (f g : ExpTypeSpace d p) : (f - g).toLp = f.toLp - g.toLp := by rfl

instance : SMul ℕ (ExpTypeSpace d p) := ⟨fun n f ↦ ⟨n • f.toLp, nsmul_mem f.mem n⟩⟩
@[simp] theorem toLp_nsmul (n : ℕ) (f : ExpTypeSpace d p) : (n • f).toLp = n • f.toLp := by rfl

instance : SMul ℤ (ExpTypeSpace d p) := ⟨fun n f ↦ ⟨n • f.toLp, zsmul_mem f.mem n⟩⟩
@[simp] theorem toLp_zsmul (n : ℤ) (f : ExpTypeSpace d p) : (n • f).toLp = n • f.toLp := by rfl

instance : SMul ℂ (ExpTypeSpace d p) :=
  ⟨fun c f ↦ ⟨c • f.toLp, smul_mem_expTypeSubgroup c f.mem⟩⟩
@[simp] theorem toLp_smul (c : ℂ) (f : ExpTypeSpace d p) : (c • f).toLp = c • f.toLp := by rfl

instance : AddCommGroup (ExpTypeSpace d p) :=
  Function.Injective.addCommGroup toLp (fun _ _ ↦ ExpTypeSpace.ext) toLp_zero toLp_add toLp_neg
    toLp_sub (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Canonical additive embedding `ExpTypeSpace d p →+ Lp ℂ p volume`. -/
def toLpHom (d : ℕ) (p : ℝ≥0∞) : ExpTypeSpace d p →+ Lp ℂ p (volume : Measure (Euc d)) where
  toFun := toLp
  map_zero' := toLp_zero
  map_add' := toLp_add

@[simp] theorem toLpHom_apply (f : ExpTypeSpace d p) : toLpHom d p f = f.toLp := by rfl
theorem toLpHom_injective : Function.Injective (toLpHom d p) := fun _ _ ↦ ExpTypeSpace.ext

/-- Construct an element of `ExpTypeSpace d p` from a function in `expTypeBandSubgroup d p t`. -/
def ofBand {t : ℝ} (ht : 0 ≤ t) {f : Lp ℂ p (volume : Measure (Euc d))}
    (hf : f ∈ expTypeBandSubgroup d p t) : ExpTypeSpace d p :=
  ⟨f, t, ht, hf⟩

@[simp] theorem toLp_ofBand {t : ℝ} (ht : 0 ≤ t) {f : Lp ℂ p (volume : Measure (Euc d))}
    (hf : f ∈ expTypeBandSubgroup d p t) : (ofBand ht hf).toLp = f := by rfl

end ExpTypeSpace

/-- Band-radius functional `sInf {t ≥ 0 | g ∈ expTypeBandSubgroup d p t}` on `ExpTypeSpace d p`. -/
def expTypeRadius {d : ℕ} {p : ℝ≥0∞} (g : ExpTypeSpace d p) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ g.toLp ∈ expTypeBandSubgroup d p t}

theorem expTypeRadius_def {d : ℕ} {p : ℝ≥0∞} (g : ExpTypeSpace d p) :
    expTypeRadius g = sInf {t : ℝ | 0 ≤ t ∧ g.toLp ∈ expTypeBandSubgroup d p t} := by rfl

instance {d : ℕ} {p : ℝ≥0∞} : Norm (ExpTypeSpace d p) := ⟨expTypeRadius⟩

theorem ExpTypeSpace.norm_def {d : ℕ} {p : ℝ≥0∞} (g : ExpTypeSpace d p) :
    ‖g‖ = expTypeRadius g := by rfl

private theorem expTypeRadius_set_nonempty {d : ℕ} {p : ℝ≥0∞} (g : ExpTypeSpace d p) :
    {t : ℝ | 0 ≤ t ∧ g.toLp ∈ expTypeBandSubgroup d p t}.Nonempty :=
  g.mem

private theorem expTypeRadius_set_bddBelow {d : ℕ} {p : ℝ≥0∞} (g : ExpTypeSpace d p) :
    BddBelow {t : ℝ | 0 ≤ t ∧ g.toLp ∈ expTypeBandSubgroup d p t} :=
  ⟨0, fun _ ht ↦ ht.1⟩

theorem expTypeRadius_nonneg {d : ℕ} {p : ℝ≥0∞} (g : ExpTypeSpace d p) :
    0 ≤ expTypeRadius g :=
  Real.sInf_nonneg fun _ ht ↦ ht.1

@[simp]
theorem expTypeRadius_zero (d : ℕ) (p : ℝ≥0∞) : expTypeRadius (0 : ExpTypeSpace d p) = 0 :=
  le_antisymm
    (csInf_le (expTypeRadius_set_bddBelow 0) ⟨le_rfl, (expTypeBandSubgroup d p 0).zero_mem⟩)
    (expTypeRadius_nonneg 0)

theorem expTypeRadius_le_of_mem {d : ℕ} {p : ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t)
    {f : Lp ℂ p (volume : Measure (Euc d))} (hf : f ∈ expTypeBandSubgroup d p t) :
    expTypeRadius (ExpTypeSpace.ofBand ht hf) ≤ t :=
  csInf_le (expTypeRadius_set_bddBelow _) ⟨ht, hf⟩

theorem expTypeRadius_neg {d : ℕ} {p : ℝ≥0∞} (g : ExpTypeSpace d p) :
    expTypeRadius (-g) = expTypeRadius g := by
  have hset : {t : ℝ | 0 ≤ t ∧ (-g).toLp ∈ expTypeBandSubgroup d p t} =
      {t : ℝ | 0 ≤ t ∧ g.toLp ∈ expTypeBandSubgroup d p t} := by
    ext t; simp [ExpTypeSpace.toLp_neg]
  simp only [expTypeRadius_def, hset]

theorem expTypeRadius_smul {d : ℕ} {p : ℝ≥0∞} {c : ℂ} (hc : c ≠ 0) (g : ExpTypeSpace d p) :
    expTypeRadius (c • g) = expTypeRadius g := by
  have hset : {t : ℝ | 0 ≤ t ∧ (c • g).toLp ∈ expTypeBandSubgroup d p t} =
      {t : ℝ | 0 ≤ t ∧ g.toLp ∈ expTypeBandSubgroup d p t} := by
    ext t; refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ smul_mem_expTypeBandSubgroup c h⟩
    have heq : g.toLp = c⁻¹ • (c • g).toLp := by
      simp [ExpTypeSpace.toLp_smul, inv_smul_smul₀ hc]
    rw [heq]; exact smul_mem_expTypeBandSubgroup c⁻¹ h
  simp only [expTypeRadius_def, hset]

theorem expTypeRadius_add_le_max {d : ℕ} {p : ℝ≥0∞} (g₁ g₂ : ExpTypeSpace d p) :
    expTypeRadius (g₁ + g₂) ≤ max (expTypeRadius g₁) (expTypeRadius g₂) := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hex₁ : ∃ t₁ ∈ {t : ℝ | 0 ≤ t ∧ g₁.toLp ∈ expTypeBandSubgroup d p t},
      t₁ < max (expTypeRadius g₁) (expTypeRadius g₂) + ε := by
    refine exists_lt_of_csInf_lt (expTypeRadius_set_nonempty g₁) ?_
    exact lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ hε)
  have hex₂ : ∃ t₂ ∈ {t : ℝ | 0 ≤ t ∧ g₂.toLp ∈ expTypeBandSubgroup d p t},
      t₂ < max (expTypeRadius g₁) (expTypeRadius g₂) + ε := by
    refine exists_lt_of_csInf_lt (expTypeRadius_set_nonempty g₂) ?_
    exact lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right _ hε)
  rcases hex₁ with ⟨t₁, ⟨ht₁, hg₁⟩, hlt₁⟩
  rcases hex₂ with ⟨t₂, ⟨ht₂, hg₂⟩, hlt₂⟩
  have hmem : (g₁ + g₂).toLp ∈ expTypeBandSubgroup d p (max t₁ t₂) :=
    (expTypeBandSubgroup d p (max t₁ t₂)).add_mem
      (expTypeBandSubgroup_mono (le_max_left t₁ t₂) hg₁)
      (expTypeBandSubgroup_mono (le_max_right t₁ t₂) hg₂)
  have hle : expTypeRadius (g₁ + g₂) ≤ max t₁ t₂ :=
    csInf_le (expTypeRadius_set_bddBelow _) ⟨le_max_of_le_left ht₁, hmem⟩
  exact hle.trans_lt (max_lt hlt₁ hlt₂)

theorem expTypeRadius_add_le {d : ℕ} {p : ℝ≥0∞} (g₁ g₂ : ExpTypeSpace d p) :
    expTypeRadius (g₁ + g₂) ≤ expTypeRadius g₁ + expTypeRadius g₂ :=
  (expTypeRadius_add_le_max g₁ g₂).trans
    (max_le (le_add_of_nonneg_right (expTypeRadius_nonneg g₂))
      (le_add_of_nonneg_left (expTypeRadius_nonneg g₁)))

theorem isVanishingOn_fourier_expType {d : ℕ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (g : ExpTypeSpace d p) :
    Distribution.IsVanishingOn (𝓕 (g.toLp : 𝓢'(Euc d, ℂ)) : 𝓢'(Euc d, ℂ))
      (Metric.closedBall (0 : Euc d) (expTypeRadius g / (2 * Real.pi)))ᶜ := by
  intro ψ hψ
  obtain ⟨δ, hδ_pos, hψ_gap⟩ := exists_pos_gap_compl_closedBall (isClosed_tsupport _) hψ
  have hlt : expTypeRadius g < expTypeRadius g + 2 * Real.pi * δ := by
    have h2pi : 0 < 2 * Real.pi * δ := by positivity
    linarith
  obtain ⟨t, ⟨ht_nn, ht_mem⟩, ht_lt⟩ := exists_lt_of_csInf_lt (expTypeRadius_set_nonempty g) hlt
  obtain ⟨G, hG, hgG⟩ := mem_expTypeBandSubgroup_iff.mp ht_mem
  have hvan : Distribution.IsVanishingOn (𝓕 (g.toLp : 𝓢'(Euc d, ℂ)) : 𝓢'(Euc d, ℂ))
      (Metric.closedBall (0 : Euc d) (t / (2 * Real.pi)))ᶜ :=
    (Complex.isVanishingOn_fourier_iff_exists_hasExpTypeOnBand ht_nn g.toLp).mpr ⟨G, hG, hgG⟩
  refine hvan ψ (hψ_gap.trans (Set.compl_subset_compl.mpr (Metric.closedBall_subset_closedBall ?_)))
  have hdiv : t / (2 * Real.pi) ≤ expTypeRadius g / (2 * Real.pi) + δ := by
    rw [div_le_iff₀ Real.two_pi_pos]
    calc t ≤ expTypeRadius g + 2 * Real.pi * δ := ht_lt.le
      _ = (expTypeRadius g / (2 * Real.pi) + δ) * (2 * Real.pi) := by
        field_simp [Real.two_pi_pos.ne']
  exact hdiv

theorem mem_expTypeBandSubgroup_expTypeRadius {d : ℕ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (g : ExpTypeSpace d p) :
    g.toLp ∈ expTypeBandSubgroup d p (expTypeRadius g) :=
  (Complex.isVanishingOn_fourier_iff_exists_hasExpTypeOnBand
    (expTypeRadius_nonneg g) g.toLp).mp (isVanishingOn_fourier_expType g)

theorem norm_le_iff_mem_expTypeBandSubgroup {d : ℕ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    {t : ℝ} (ht : 0 ≤ t) (g : ExpTypeSpace d p) :
    ‖g‖ ≤ t ↔ g.toLp ∈ expTypeBandSubgroup d p t :=
  ⟨fun h ↦ expTypeBandSubgroup_mono h (mem_expTypeBandSubgroup_expTypeRadius g),
    fun h ↦ csInf_le (expTypeRadius_set_bddBelow g) ⟨ht, h⟩⟩

theorem expTypeRadius_eq_zero_iff {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (g : ExpTypeSpace d p) :
    expTypeRadius g = 0 ↔ g = 0 := by
  refine ⟨fun h0 ↦ ?_, by rintro rfl; exact expTypeRadius_zero d p⟩
  have hmem0 : g.toLp ∈ expTypeBandSubgroup d p 0 := by
    simpa [h0] using mem_expTypeBandSubgroup_expTypeRadius g
  obtain ⟨G, hG, hgG⟩ := mem_expTypeBandSubgroup_iff.mp hmem0
  exact ExpTypeSpace.ext (Complex.eq_zero_of_hasExpTypeOnBand_zero_memLp hd hp_top hG g.toLp hgG).1

/-- For `0 < d` and `1 ≤ p < ∞`, `(ExpTypeSpace d p, expTypeRadius)` is a `1`-quasi-normed
Abelian group. -/
theorem ExpTypeSpace.isQuasiNormedGroup {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) :
    NormedSpace.IsQuasiNormedGroup (ExpTypeSpace d p) 1 := by
  refine ⟨le_rfl, fun x ↦ expTypeRadius_nonneg x, fun x ↦ expTypeRadius_eq_zero_iff hd hp_top x,
    fun x ↦ expTypeRadius_neg x, fun x y ↦ ?_⟩
  simpa only [ExpTypeSpace.norm_def, one_mul] using expTypeRadius_add_le x y

/-- The paper's printed formula `‖g‖_{L^p} + expTypeRadius g` (`oll2024.tex` line 762). -/
def printedExpTypeQuasiNorm {d : ℕ} {p : ℝ≥0∞} (g : ExpTypeSpace d p) : ℝ :=
  ‖g.toLp‖ + expTypeRadius g

theorem printedExpTypeQuasiNorm_def {d : ℕ} {p : ℝ≥0∞} (g : ExpTypeSpace d p) :
    printedExpTypeQuasiNorm g = ‖g.toLp‖ + expTypeRadius g := by rfl

/-- The printed formula `‖g‖_{L^p} + expTypeRadius g` is **not homogeneous**: for every
`g : ExpTypeSpace d p` with `0 < expTypeRadius g`, `|2 • g| ≠ 2 * |g|`. -/
theorem printedExpTypeQuasiNorm_not_homogeneous {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : ExpTypeSpace d p) (hg : 0 < expTypeRadius g) :
    printedExpTypeQuasiNorm ((2 : ℕ) • g) ≠ 2 * printedExpTypeQuasiNorm g := by
  have h2 : (2 : ℕ) • g = (2 : ℂ) • g := by
    ext1; simp [ExpTypeSpace.toLp_smul, two_smul]
  rw [h2, printedExpTypeQuasiNorm_def, printedExpTypeQuasiNorm_def,
    expTypeRadius_smul (by norm_num : (2 : ℂ) ≠ 0), ExpTypeSpace.toLp_smul, norm_smul,
    Complex.norm_ofNat]
  linarith

private lemma schwartz_bump_fourierInv_ne_zero {d : ℕ} (p : ℝ≥0∞) [hp : Fact (1 ≤ p)]
    (χ : ContDiffBump (0 : Euc d)) :
    let ψ : 𝓢(Euc d, ℂ) :=
      (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp χ.contDiff)
    (𝓕⁻ ψ).toLp p (volume : Measure (Euc d)) ≠ 0 ∧
      (𝓕⁻ ψ).toLp p (volume : Measure (Euc d)) ∈
        expTypeBandSubgroup d p (2 * Real.pi * χ.rOut) := by
  intro ψ
  have hψ_coe : (ψ : Euc d → ℂ) = fun ξ ↦ (χ ξ : ℂ) :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hχ_nonneg : ∀ x : Euc d, 0 ≤ χ x * χ x := fun x ↦ mul_self_nonneg (χ x)
  have hχ_int : Integrable (fun x : Euc d ↦ χ x * χ x) volume := by
    have hcont : Continuous (fun x : Euc d ↦ χ x * χ x) := χ.continuous.mul χ.continuous
    have hsupp : HasCompactSupport (fun x : Euc d ↦ χ x * χ x) :=
      χ.hasCompactSupport.mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hχ_pos : 0 < ∫ x : Euc d, χ x * χ x := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hχ_nonneg hχ_int]
    have hopen : IsOpen (Function.support fun x : Euc d ↦ χ x * χ x) :=
      (χ.continuous.mul χ.continuous).isOpen_support
    have h0_mem : (0 : Euc d) ∈ Function.support fun x : Euc d ↦ χ x * χ x := by
      simp [Function.mem_support, χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)]
    exact hopen.measure_pos volume ⟨0, h0_mem⟩
  have hLp_ne : (𝓕⁻ ψ).toLp p (volume : Measure (Euc d)) ≠ 0 := by
    intro h0
    have hD0 : (((𝓕⁻ ψ).toLp p (volume : Measure (Euc d)) : 𝓢'(Euc d, ℂ))) = 0 := by
      simp [h0, Lp.toTemperedDistribution_zero]
    rw [Lp.toTemperedDistribution_toLp_eq] at hD0
    have hF0 : 𝓕 ((𝓕⁻ ψ : 𝓢(Euc d, ℂ)) : 𝓢'(Euc d, ℂ)) = 0 := by
      simpa using congrArg 𝓕 hD0
    rw [TemperedDistribution.fourier_toTemperedDistributionCLM_eq,
      FourierTransform.fourier_fourierInv_eq] at hF0
    have hpair : ((ψ : 𝓢'(Euc d, ℂ)) ψ) = 0 := by rw [hF0]; rfl
    rw [SchwartzMap.toTemperedDistributionCLM_apply_apply volume] at hpair
    have hval : (∫ x : Euc d, ψ x • ψ x) = ((∫ x : Euc d, χ x * χ x : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [hψ_coe, smul_eq_mul]
    rw [hval, Complex.ofReal_eq_zero] at hpair
    exact hχ_pos.ne' hpair
  have hvan : Distribution.IsVanishingOn
      (𝓕 (((𝓕⁻ ψ).toLp p (volume : Measure (Euc d)) : 𝓢'(Euc d, ℂ))) : 𝓢'(Euc d, ℂ))
      (Metric.closedBall (0 : Euc d) ((2 * Real.pi * χ.rOut) / (2 * Real.pi)))ᶜ := by
    rw [Lp.toTemperedDistribution_toLp_eq,
      TemperedDistribution.fourier_toTemperedDistributionCLM_eq,
      FourierTransform.fourier_fourierInv_eq]
    intro η hη
    rw [SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
    have hzero : ∫ x : Euc d, η x * ψ x = 0 := by
      refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
      by_cases hx :
          x ∈ Metric.closedBall (0 : Euc d) ((2 * Real.pi * χ.rOut) / (2 * Real.pi))
      · have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hη hm hx
        simp [hη0]
      · have hnorm : χ.rOut < ‖x‖ := by
          have hx' : ¬ ‖x‖ ≤ χ.rOut := by
            simpa [Metric.mem_closedBall, dist_zero_right,
              mul_div_cancel_left₀ _ Real.two_pi_pos.ne'] using hx
          exact lt_of_not_ge hx'
        have hχ0 : χ x = 0 := χ.zero_of_le_dist (by simpa [dist_zero_right] using hnorm.le)
        simp [hψ_coe, hχ0]
    simpa [smul_eq_mul] using hzero
  have hrOut_nn : 0 ≤ 2 * Real.pi * χ.rOut := by
    have := χ.rOut_pos; positivity
  refine ⟨hLp_ne, ?_⟩
  exact (Complex.isVanishingOn_fourier_iff_exists_hasExpTypeOnBand hrOut_nn _).mp hvan

/-- Explicit witness `g : ExpTypeSpace d p` with `0 < expTypeRadius g` (for `0 < d`, `1 ≤ p < ∞`),
making `printedExpTypeQuasiNorm_not_homogeneous` non-vacuous. -/
theorem exists_expTypeRadius_pos {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) :
    ∃ g : ExpTypeSpace d p, 0 < expTypeRadius g := by
  let χ : ContDiffBump (0 : Euc d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨hLp_ne, hband⟩ := schwartz_bump_fourierInv_ne_zero p χ
  have hrOut_nn : 0 ≤ 2 * Real.pi * χ.rOut := by
    have := χ.rOut_pos; positivity
  let g : ExpTypeSpace d p := ExpTypeSpace.ofBand hrOut_nn hband
  have hg_ne : g ≠ 0 := fun h0 ↦ hLp_ne (congrArg ExpTypeSpace.toLp h0)
  have hrad_ne : expTypeRadius g ≠ 0 := mt (expTypeRadius_eq_zero_iff hd hp_top g).mp hg_ne
  exact ⟨g, lt_of_le_of_ne (expTypeRadius_nonneg g) (Ne.symm hrad_ne)⟩

/-- Compatible quasi-normed group couple `(ℰ_p(ℝ^d), L^p(ℝ^d))` inside `Lp ℂ p volume`
with `K₀ = 1` and `K₁ = 1`. -/
def expTypeLpCouple (d : ℕ) (hd : 0 < d) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    Interpolation.GroupCouple (ExpTypeSpace d p) (Lp ℂ p (volume : Measure (Euc d)))
      (Lp ℂ p (volume : Measure (Euc d))) where
  embed₀ := ExpTypeSpace.toLpHom d p
  embed₁ := AddMonoidHom.id _
  embed₀_injective := ExpTypeSpace.toLpHom_injective
  embed₁_injective := injective_id
  K₀ := 1
  K₁ := 1
  quasi₀ := ExpTypeSpace.isQuasiNormedGroup hd hp_top
  quasi₁ := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup _

/-- The couple `(ℰ_p(ℝ^d), L^p(ℝ^d))` is sequentially separated. -/
theorem isSeparated_expTypeLpCouple (d : ℕ) (hd : 0 < d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) :
    (expTypeLpCouple d hd p hp_top).IsSeparated := by
  rw [Interpolation.GroupCouple.isSeparated_iff]
  intro a₀ a₁ v hv ht₀ ht₁
  have hlim_a₁ : Tendsto a₁ atTop (𝓝 0) := by
    simpa only [← tendsto_zero_iff_norm_tendsto_zero] using ht₁
  have hlim_a₀ : Tendsto (fun n ↦ (a₀ n).toLp) atTop (𝓝 v) := by
    have heq : (fun n ↦ (a₀ n).toLp) = fun n ↦ v - a₁ n := by
      ext1 n; exact eq_sub_of_add_eq (hv n)
    rw [heq]; simpa using tendsto_const_nhds.sub hlim_a₁
  have hlim_S' : Tendsto (fun n ↦ ((a₀ n).toLp : 𝓢'(Euc d, ℂ))) atTop (𝓝 (v : 𝓢'(Euc d, ℂ))) :=
    ((Lp.toTemperedDistributionCLM ℂ (volume : Measure (Euc d)) p).continuous.tendsto v).comp
      hlim_a₀
  have hlim_F : Tendsto (fun n ↦ 𝓕 ((a₀ n).toLp : 𝓢'(Euc d, ℂ))) atTop
      (𝓝 (𝓕 (v : 𝓢'(Euc d, ℂ)))) :=
    ((FourierTransform.fourierCLM ℂ 𝓢'(Euc d, ℂ)).continuous.tendsto _).comp hlim_S'
  have hvan0 : Distribution.IsVanishingOn (𝓕 (v : 𝓢'(Euc d, ℂ)) : 𝓢'(Euc d, ℂ))
      (Metric.closedBall (0 : Euc d) (0 / (2 * Real.pi)))ᶜ := by
    intro ψ hψ
    have h0_not : (0 : Euc d) ∉ tsupport (ψ : Euc d → ℂ) := fun hmem ↦
      hψ hmem (Metric.mem_closedBall_self (by norm_num))
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.isOpen_iff.mp (isClosed_tsupport _).isOpen_compl 0 h0_not
    have hev_lt : ∀ᶠ n in atTop, expTypeRadius (a₀ n) < 2 * Real.pi * r := by
      have ht₀' : Tendsto (fun n ↦ expTypeRadius (a₀ n)) atTop (𝓝 0) := ht₀
      exact ht₀' (Iio_mem_nhds (by positivity : (0 : ℝ) < 2 * Real.pi * r))
    have hev_zero : ∀ᶠ n in atTop, (𝓕 ((a₀ n).toLp : 𝓢'(Euc d, ℂ))) ψ = 0 := by
      filter_upwards [hev_lt] with n hn
      have hts : tsupport (ψ : Euc d → ℂ) ⊆
          (Metric.closedBall (0 : Euc d) (expTypeRadius (a₀ n) / (2 * Real.pi)))ᶜ := by
        refine subset_trans (Set.subset_compl_comm.mp hr_sub) (Set.compl_subset_compl.mpr ?_)
        exact Metric.closedBall_subset_ball ((div_lt_iff₀ Real.two_pi_pos).mpr
          (by simpa [mul_comm] using hn))
      exact isVanishingOn_fourier_expType (a₀ n) ψ hts
    have hpair : Tendsto (fun n ↦ (𝓕 ((a₀ n).toLp : 𝓢'(Euc d, ℂ))) ψ) atTop
        (𝓝 ((𝓕 (v : 𝓢'(Euc d, ℂ))) ψ)) :=
      (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hlim_F) ψ
    exact tendsto_nhds_unique hpair (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
  obtain ⟨G, hG, hvG⟩ :=
    (Complex.isVanishingOn_fourier_iff_exists_hasExpTypeOnBand le_rfl v).mp hvan0
  exact (Complex.eq_zero_of_hasExpTypeOnBand_zero_memLp hd hp_top hG v hvG).1

section CoupleAPI

variable {d : ℕ} {hd : 0 < d} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp_top : p ≠ ∞}

@[simp] theorem expTypeLpCouple_K₀ : (expTypeLpCouple d hd p hp_top).K₀ = 1 := by rfl
@[simp] theorem expTypeLpCouple_K₁ : (expTypeLpCouple d hd p hp_top).K₁ = 1 := by rfl
@[simp] theorem expTypeLpCouple_embed₀_apply (g : ExpTypeSpace d p) :
    (expTypeLpCouple d hd p hp_top).embed₀ g = g.toLp := by rfl
@[simp] theorem expTypeLpCouple_embed₁_apply (a : Lp ℂ p (volume : Measure (Euc d))) :
    (expTypeLpCouple d hd p hp_top).embed₁ a = a := by rfl

theorem expTypeLpCouple_sndToSum_injective :
    Function.Injective (expTypeLpCouple d hd p hp_top).sndToSum :=
  (expTypeLpCouple d hd p hp_top).sndToSum_injective

/-- Pointwise identity relating `(expTypeLpCouple d hd p hp_top).eFunctional t` to best
`L^p` approximation by `expTypeBandSubgroup d p t` for `t ≥ 0`. -/
theorem eFunctional_expTypeLpCouple_eq {t : ℝ} (ht : 0 ≤ t)
    (a : Lp ℂ p (volume : Measure (Euc d))) :
    (expTypeLpCouple d hd p hp_top).eFunctional t
        ((expTypeLpCouple d hd p hp_top).sndToSum a) =
      ⨅ (g : Lp ℂ p (volume : Measure (Euc d))) (_ : g ∈ expTypeBandSubgroup d p t),
        ENNReal.ofReal ‖a - g‖ := by
  let C := expTypeLpCouple d hd p hp_top
  refine le_antisymm ?_ ?_
  · refine le_iInf fun g ↦ le_iInf fun hg ↦ ?_
    let g₀ : ExpTypeSpace d p := ExpTypeSpace.ofBand ht hg
    have hdecomp : C.fstToSum g₀ + C.sndToSum (a - g) = C.sndToSum a := by
      ext1; simp [C, g₀]
    exact C.eFunctional_le_of_decomp hdecomp (expTypeRadius_le_of_mem ht hg)
  · rw [C.eFunctional_def]
    refine le_iInf fun g₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hdecomp ↦ le_iInf fun hg₀ ↦ ?_
    have ha₁ : a₁ = a - g₀.toLp := by
      have hv := congrArg Subtype.val hdecomp
      simp only [C, AddSubgroup.coe_add, Interpolation.GroupCouple.coe_fstToSum,
        Interpolation.GroupCouple.coe_sndToSum, expTypeLpCouple_embed₀_apply,
        expTypeLpCouple_embed₁_apply] at hv
      exact eq_sub_of_add_eq' hv
    rw [ha₁]
    exact iInf₂_le g₀.toLp ((norm_le_iff_mem_expTypeBandSubgroup ht g₀).mp hg₀)

/-- Bilateral Bernstein–Jackson inequalities for `(ℰ_p(ℝ^d), L^p(ℝ^d))` on `a ∈ ExpTypeSpace d p`
and Jackson inequality on `(expTypeLpCouple d hd p hp_top).ApproxScaleSpace s τ`. -/
theorem bilateral_expTypeLp {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0) {t : ℝ} (ht : 0 < t)
    (a : ExpTypeSpace d p) :
    let C := expTypeLpCouple d hd p hp_top
    let u := C.fstToSum a
    ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t u ≤
      ENNReal.ofReal (sharpJacksonConst s τ) * C.approxScaleENorm s τ u ∧
    C.approxScaleENorm s τ u ≤
      ENNReal.ofReal (sharpBernsteinConst s τ) *
        ENNReal.ofReal (expTypeRadius a ^ s * ‖a.toLp‖) ∧
    ENNReal.ofReal (sharpJacksonConst s τ) * C.approxScaleENorm s τ u ≤
      ENNReal.ofReal (expTypeRadius a ^ s * ‖a.toLp‖) := by
  intro C u
  let x : C.InterType := ⟨(a, a.toLp), C.mem_interSubgroup_iff.mpr rfl⟩
  have hx_sum : C.interToSum x = u := by rw [C.interToSum_apply, C.interFst_apply]
  have hx_fst : C.interFst x = a := C.interFst_apply x
  have hx_snd : C.interSnd x = a.toLp := C.interSnd_apply x
  have hJ : ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t u ≤
      ENNReal.ofReal (sharpJacksonConst s τ) * C.approxScaleENorm s τ u := by
    simpa only [← sharpJacksonConst_apply] using C.eFunctionalStrict_le_approxScaleENorm hs hτ ht u
  have hB : C.approxScaleENorm s τ u ≤
      ENNReal.ofReal (sharpBernsteinConst s τ) *
        ENNReal.ofReal (expTypeRadius a ^ s * ‖a.toLp‖) := by
    rw [← hx_sum]
    simpa only [← sharpBernsteinConst_apply, hx_fst, hx_snd, ExpTypeSpace.norm_def] using
      C.approxScaleENorm_interToSum_le hs hτ x
  refine ⟨hJ, hB, ?_⟩
  refine (by gcongr : ENNReal.ofReal (sharpJacksonConst s τ) * C.approxScaleENorm s τ u ≤
      ENNReal.ofReal (sharpJacksonConst s τ) *
        (ENNReal.ofReal (sharpBernsteinConst s τ) *
          ENNReal.ofReal (expTypeRadius a ^ s * ‖a.toLp‖))).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sharpJacksonConst_pos hs hτ).le,
    sharpJacksonConst_mul_sharpBernsteinConst hs hτ, ENNReal.ofReal_one, one_mul]

end CoupleAPI

end Example1ExponentialType

end Papers.arxiv_2405_09775
