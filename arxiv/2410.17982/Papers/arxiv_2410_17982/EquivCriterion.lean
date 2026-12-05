module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi Zhang, Yingpu Deng, "An Explicit
   Construction of Orthogonal Basis in $p$-adic Fields", arXiv:2410.17982v1,
   https://arxiv.org/abs/2410.17982v1, DOI: https://doi.org/10.4208/cmr.2025-0025. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Papers.arxiv_2410_17982.Defs

/-!
# Weil's Existence Theorem and Equivalent Criteria for Orthogonal Bases

This module formalizes Proposition 2.1 (Weil [ref-5], p. 26) from Section 2.1 and all results of
Section 3 of Chi Zhang and Yingpu Deng, *An Explicit Construction of Orthogonal Basis in $p$-adic
Fields* (`arXiv:2410.17982`):

* `proposition_2_1` and `proposition_2_1_basis`: every finite-dimensional ultrametric normed
  vector space `V` over `ℚ_[p]` decomposes into a direct sum of `1`-dimensional orthogonal
  subspaces (equivalently admits an orthogonal basis).
* `lemma_3_1` (`\label{le-1.1}`): a basis of `V` over `ℚ_[p]` is orthogonal iff the norm maximum
  identity holds on primitive `ℤ_[p]`-linear combinations (`∃ i, ¬ (p : ℤ_[p]) ∣ a i`).
* `lemma_3_2` (`\label{le-1.2}`): an equal-norm basis of `V` (`‖α i‖ = λ₁`) is orthogonal iff
  `‖∑ i, a i • α i‖ < λ₁` for `a i ∈ ℤ_[p]` implies `(p : ℤ_[p]) ∣ a i` for all `i`.
* `theorem_3_3` (`\label{th-1.3}`): for a subspace `V ⊆ K` of a finite extension `K/ℚ_[p]` with
  equal-norm basis `α_1, ..., α_m` (`‖α_i‖ = ‖π^s‖`), orthogonality over `ℚ_[p]` is equivalent
  to `𝔽_p`-linear independence of the residues `π^{-s} α_i mod 𝓂[K]` in `𝓀[K]`.
* `remark_3_4`: in a totally ramified extension `K/ℚ_[p]`, no two vectors of equal norm can appear
  at distinct indices in an orthogonal basis of any `ℚ_[p]`-subspace `V ⊆ K`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_17982

open scoped ValuativeRel NNReal

/-! ### Section 2.1: Weil's Proposition 2.1 (Existence of Orthogonal Decomposition) -/

section WeilExistence

variable (p : ℕ) [Fact p.Prime]
variable {V : Type*} [NormedAddCommGroup V] [IsUltrametricDist V] [NormedSpace ℚ_[p] V]

/-- Best-approximation orthogonality step: if `w₀ ∈ W` minimizes `‖x - w‖` over `w ∈ W` for
`x ∉ W`, then the residual `e = x - w₀` is nonzero and `ℚ_[p] ∙ e` is orthogonal to `W`. -/
theorem isOrthogonalSubspaces_span_sub_of_min {W : Submodule ℚ_[p] V} {x w₀ : V}
    (hw₀ : w₀ ∈ W) (hx : x ∉ W) (hmin : ∀ w ∈ W, ‖x - w₀‖ ≤ ‖x - w‖) :
    x - w₀ ≠ 0 ∧
      IsOrthogonalSubspaces p (Submodule.span ℚ_[p] {x - w₀}) W ∧
      ∀ a : ℚ_[p], ∀ w ∈ W, ‖a • (x - w₀) + w‖ = max ‖a • (x - w₀)‖ ‖w‖ := by
  set e := x - w₀
  have he : e ≠ 0 := by
    intro h0
    apply hx
    have hxeq : x = w₀ := sub_eq_zero.mp h0
    rw [hxeq]
    exact hw₀
  have hnorm : ∀ a : ℚ_[p], ∀ w ∈ W, ‖a • e + w‖ = max ‖a • e‖ ‖w‖ := by
    intro a w hw
    by_cases ha : a = 0
    · subst ha
      simp
    · apply le_antisymm (IsUltrametricDist.norm_add_le_max _ _)
      have hmem : w₀ - a⁻¹ • w ∈ W := W.sub_mem hw₀ (W.smul_mem a⁻¹ hw)
      have hmin' : ‖e‖ ≤ ‖x - (w₀ - a⁻¹ • w)‖ := hmin _ hmem
      have hrew : x - (w₀ - a⁻¹ • w) = e + a⁻¹ • w := by
        dsimp only [e]
        abel
      rw [hrew] at hmin'
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hle1 : ‖a • e‖ ≤ ‖a • e + w‖ := by
        have hmul : ‖a‖ * ‖e‖ ≤ ‖a‖ * ‖e + a⁻¹ • w‖ :=
          mul_le_mul_of_nonneg_left hmin' ha_pos.le
        have hsmul : a • (e + a⁻¹ • w) = a • e + w := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ ha, one_smul]
        rwa [← norm_smul, ← norm_smul, hsmul] at hmul
      have hle2 : ‖w‖ ≤ ‖a • e + w‖ := by
        have hsub : w = (a • e + w) + -(a • e) := by abel
        have hult : ‖w‖ ≤ max ‖a • e + w‖ ‖-(a • e)‖ := by
          conv_lhs => rw [hsub]
          exact IsUltrametricDist.norm_add_le_max (a • e + w) (-(a • e))
        rw [norm_neg] at hult
        exact le_trans hult (max_le le_rfl hle1)
      exact max_le hle1 hle2
  refine ⟨he, isOrthogonalSubspaces_of_norm_add_eq_max p fun u hu w hw => ?_, hnorm⟩
  rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
  exact hnorm a w hw

/-- Every finite-dimensional `ℚ_[p]`-subspace `W ⊆ V` admits a best approximation to any `x : V`,
because `ℚ_[p]` is proper (`LocallyCompactSpace ℚ_[p]`) and ultrametricity bounds distant points. -/
theorem exists_best_approx_of_finiteDimensional (W : Submodule ℚ_[p] V)
    [FiniteDimensional ℚ_[p] W] (x : V) :
    ∃ w₀ ∈ W, ∀ w ∈ W, ‖x - w₀‖ ≤ ‖x - w‖ := by
  let _ : ProperSpace W := FiniteDimensional.proper ℚ_[p] W
  have hcomp : IsCompact (Metric.closedBall (0 : W) ‖x‖) := isCompact_closedBall (0 : W) ‖x‖
  have hne : (Metric.closedBall (0 : W) ‖x‖).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (norm_nonneg x)⟩
  have hcont : Continuous (fun w : W => ‖x - (w : V)‖) :=
    (continuous_const.sub continuous_subtype_val).norm
  obtain ⟨w₀, hw₀_ball, hw₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hw₀_le_x : ‖x - (w₀ : V)‖ ≤ ‖x‖ := by
    have h0 : (0 : W) ∈ Metric.closedBall (0 : W) ‖x‖ :=
      Metric.mem_closedBall_self (norm_nonneg x)
    simpa using hw₀_min h0
  refine ⟨(w₀ : V), w₀.2, fun w hw => ?_⟩
  let w' : W := ⟨w, hw⟩
  by_cases hball : w' ∈ Metric.closedBall (0 : W) ‖x‖
  · exact hw₀_min hball
  · have hgt : ‖x‖ < ‖w‖ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hball
      exact lt_of_not_ge hball
    have hxw : ‖x - w‖ = ‖w‖ := by
      have hne_norm : ‖x‖ ≠ ‖-w‖ := by
        rw [norm_neg]
        exact ne_of_lt hgt
      calc
        ‖x - w‖ = ‖x + -w‖ := by rw [sub_eq_add_neg]
        _ = max ‖x‖ ‖-w‖ := norm_add_eq_max_of_norm_ne hne_norm
        _ = ‖w‖ := by
          rw [norm_neg]
          exact max_eq_right hgt.le
    rw [hxw]
    exact le_trans hw₀_le_x hgt.le

omit [IsUltrametricDist V] in
/-- Appending a vector `e ≠ 0` orthogonal to `W₀` extends an orthogonal basis `α₀ : Fin k → W₀`
to an orthogonal family in `V` of size `k + 1` spanning `W₀ ⊔ (ℚ_[p] ∙ e)`. -/
theorem isOrthogonalFamily_snoc_of_orthogonal {k : ℕ} {W₀ : Submodule ℚ_[p] V}
    {α₀ : Fin k → W₀} (hα₀ : IsOrthogonalBasis p α₀) {e : V} (he : e ≠ 0)
    (horth : ∀ a : ℚ_[p], ∀ w ∈ W₀, ‖a • e + w‖ = max ‖a • e‖ ‖w‖) :
    IsOrthogonalFamily p (Fin.snoc (fun i : Fin k => (α₀ i : V)) e) ∧
      Submodule.span ℚ_[p] (Set.range (Fin.snoc (fun i : Fin k => (α₀ i : V)) e)) =
        W₀ ⊔ Submodule.span ℚ_[p] {e} := by
  set β : Fin (k + 1) → V := Fin.snoc (fun i : Fin k => (α₀ i : V)) e
  have hα₀_fam : IsOrthogonalFamily p (fun i : Fin k => (α₀ i : V)) :=
    hα₀.isOrthogonalFamily_coe p
  have hnorm : ∀ c : Fin (k + 1) → ℚ_[p],
      ‖∑ j, c j • β j‖ = ((Finset.univ.sup (fun j => ‖c j • β j‖₊) : ℝ≥0) : ℝ) := by
    intro c
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin k, β i.castSucc = (α₀ i : V) := fun i => Fin.snoc_castSucc _ _ i
    have hlast : β (Fin.last k) = e := Fin.snoc_last _ _
    simp only [hcast, hlast]
    set w : V := ∑ i : Fin k, c i.castSucc • (α₀ i : V)
    have hw : w ∈ W₀ := Submodule.sum_mem W₀ fun i _ => W₀.smul_mem (c i.castSucc) (α₀ i).2
    have h1 : ‖w + c (Fin.last k) • e‖ = max ‖c (Fin.last k) • e‖ ‖w‖ := by
      rw [add_comm]
      exact horth (c (Fin.last k)) w hw
    have h2 : ‖w‖ = ((Finset.univ.sup (fun i : Fin k => ‖c i.castSucc • (α₀ i : V)‖₊) : ℝ≥0) : ℝ) :=
      hα₀_fam.2 (fun i => c i.castSucc)
    rw [h1, h2]
    have hsup_eq :
        max ‖c (Fin.last k) • e‖
          ((Finset.univ.sup (fun i : Fin k => ‖c i.castSucc • (α₀ i : V)‖₊) : ℝ≥0) : ℝ) =
          ((Finset.univ.sup (fun j : Fin (k + 1) => ‖c j • β j‖₊) : ℝ≥0) : ℝ) := by
      rw [← coe_nnNorm, ← NNReal.coe_max]
      congr 1
      apply le_antisymm
      · refine max_le ?_ ?_
        · rw [← hlast]
          exact Finset.le_sup (f := fun j : Fin (k + 1) => ‖c j • β j‖₊)
            (Finset.mem_univ (Fin.last k))
        · refine Finset.sup_le fun i _ => ?_
          rw [← hcast i]
          exact Finset.le_sup (f := fun j : Fin (k + 1) => ‖c j • β j‖₊)
            (Finset.mem_univ i.castSucc)
      · refine Finset.sup_le fun j _ => ?_
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [hlast]
          exact le_max_left _ _
        · rw [hcast i]
          exact le_trans
            (Finset.le_sup (f := fun l : Fin k => ‖c l.castSucc • (α₀ l : V)‖₊)
              (Finset.mem_univ i))
            (le_max_right _ _)
    exact hsup_eq
  have hβ_ne : ∀ j : Fin (k + 1), β j ≠ 0 := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [β] using he
    · simpa [β] using (Submodule.coe_eq_zero.not.mpr (hα₀.ne_zero p i))
  have hli : LinearIndependent ℚ_[p] β := by
    refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
    have h0 : ((Finset.univ.sup (fun l => ‖c l • β l‖₊) : ℝ≥0) : ℝ) = 0 := by
      rw [← hnorm c, hc, norm_zero]
    have hsup0 : Finset.univ.sup (fun l => ‖c l • β l‖₊) = 0 := NNReal.coe_eq_zero.mp h0
    have hle : ‖c j • β j‖₊ ≤ 0 := by
      rw [← hsup0]
      exact Finset.le_sup (f := fun l => ‖c l • β l‖₊) (Finset.mem_univ j)
    have hcj0 : c j • β j = 0 := nnNorm_eq_zero.mp (le_antisymm hle zero_le)
    exact (smul_eq_zero.mp hcj0).resolve_right (hβ_ne j)
  have hspan : Submodule.span ℚ_[p] (Set.range β) = W₀ ⊔ Submodule.span ℚ_[p] {e} := by
    have hrange : Set.range β = Set.range (fun i : Fin k => (α₀ i : V)) ∪ {e} := by
      ext y
      simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, rfl⟩
        refine Fin.lastCases ?_ (fun i => ?_) j
        · right
          simp [β]
        · left
          exact ⟨i, by simp [β]⟩
      · rintro (⟨i, rfl⟩ | rfl)
        · exact ⟨i.castSucc, by simp [β]⟩
        · exact ⟨Fin.last k, by simp [β]⟩
    rw [hrange, Submodule.span_union]
    congr 1
    have hmap : Submodule.span ℚ_[p] (Set.range (fun i : Fin k => (α₀ i : V))) =
        Submodule.map W₀.subtype (Submodule.span ℚ_[p] (Set.range α₀)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [hmap, hα₀.2.1, Submodule.map_top, Submodule.range_subtype]
  exact ⟨⟨hli, hnorm⟩, hspan⟩

/-- Auxiliary induction on dimension: every finite-dimensional ultrametric normed space over
`ℚ_[p]` of `finrank = k` admits an orthogonal basis indexed by `Fin k`. -/
private theorem exists_isOrthogonalBasis_of_finrank :
    ∀ (k : ℕ) {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
      [NormedSpace ℚ_[p] E] [FiniteDimensional ℚ_[p] E],
      Module.finrank ℚ_[p] E = k → ∃ α : Fin k → E, IsOrthogonalBasis p α
  | 0, E, _, _, _, _, hk => by
    have _ : Subsingleton E := Module.finrank_zero_iff.mp hk
    refine ⟨Fin.elim0, linearIndependent_empty_type, ?_, fun a => ?_⟩
    · exact Subsingleton.elim _ _
    · simp
  | k + 1, E, _, _, _, _, hk => by
    let b : Module.Basis (Fin (k + 1)) ℚ_[p] E := Module.finBasisOfFinrankEq ℚ_[p] E hk
    let f₀ : Fin k → E := fun i => b i.castSucc
    have hf₀_li : LinearIndependent ℚ_[p] f₀ :=
      b.linearIndependent.comp _ (Fin.castSucc_injective k)
    let W₀ : Submodule ℚ_[p] E := Submodule.span ℚ_[p] (Set.range f₀)
    have hW₀_dim : Module.finrank ℚ_[p] W₀ = k := by
      simpa using finrank_span_eq_card hf₀_li
    obtain ⟨α₀, hα₀⟩ := exists_isOrthogonalBasis_of_finrank k hW₀_dim
    let x : E := b (Fin.last k)
    have hx_not_mem : x ∉ W₀ := by
      intro hx
      have hcoord0 : ∀ y ∈ W₀, (b.repr y) (Fin.last k) = 0 := by
        intro y hy
        refine Submodule.span_induction
          (p := fun z _ => (b.repr z) (Fin.last k) = 0)
          (fun z hz => ?_) (by simp) (fun u v _ _ hu hv => by simp [hu, hv])
          (fun a u _ hu => by simp [hu]) hy
        rcases hz with ⟨i, rfl⟩
        simp [f₀, b.repr_self]
      have h1 : (b.repr x) (Fin.last k) = 1 := by simp [x]
      exact one_ne_zero (h1.symm.trans (hcoord0 x hx))
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := exists_best_approx_of_finiteDimensional p W₀ x
    obtain ⟨he_ne, -, horth⟩ :=
      isOrthogonalSubspaces_span_sub_of_min p hw₀_mem hx_not_mem hw₀_min
    obtain ⟨hfam, hspan⟩ := isOrthogonalFamily_snoc_of_orthogonal p hα₀ he_ne horth
    refine ⟨Fin.snoc (fun i : Fin k => (α₀ i : E)) (x - w₀), hfam.1, ?_, hfam.2⟩
    rw [hspan, eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro y ⟨j, rfl⟩
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hsub_mem : x - w₀ ∈ W₀ ⊔ Submodule.span ℚ_[p] {x - w₀} :=
        Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      have hw₀_sup : w₀ ∈ W₀ ⊔ Submodule.span ℚ_[p] {x - w₀} :=
        Submodule.mem_sup_left hw₀_mem
      have hadd := Submodule.add_mem _ hsub_mem hw₀_sup
      simpa [x, sub_add_cancel] using hadd
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)

/-- Proposition 2.1 (Weil [ref-5], p. 26) — basis form: every finite-dimensional ultrametric
normed vector space `V` over `ℚ_[p]` admits an orthogonal basis indexed by
`Fin (Module.finrank ℚ_[p] V)`. -/
theorem proposition_2_1_basis [FiniteDimensional ℚ_[p] V] :
    ∃ α : Fin (Module.finrank ℚ_[p] V) → V, IsOrthogonalBasis p α :=
  exists_isOrthogonalBasis_of_finrank p (Module.finrank ℚ_[p] V) rfl

/-- Proposition 2.1 (Weil [ref-5], p. 26): let `V` be a finite-dimensional ultrametric normed
vector space over `ℚ_[p]` of dimension `n > 0`. Then `V` decomposes as the direct sum of `n`
`1`-dimensional subspaces `V_1, ..., V_n` such that `‖∑ i, v i‖ = max_i ‖v i‖` for all
`v i ∈ V_i`. -/
theorem proposition_2_1 [FiniteDimensional ℚ_[p] V] {n : ℕ}
    (hn_eq : Module.finrank ℚ_[p] V = n) (hn_pos : 0 < n) :
    ∃ V_sub : Fin n → Submodule ℚ_[p] V,
      (∀ i, Module.finrank ℚ_[p] (V_sub i) = 1) ∧
      IsOrthogonalSubspaceFamily p V_sub ∧
      (⨆ i, V_sub i) = ⊤ := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  obtain ⟨α, hα⟩ := exists_isOrthogonalBasis_of_finrank p n hn_eq
  obtain ⟨hne, horth_fam, hsup⟩ := (isOrthogonalBasis_iff_directSum_lines p α).mp hα
  refine ⟨fun i => Submodule.span ℚ_[p] {α i}, fun i => ?_, horth_fam, hsup⟩
  exact finrank_span_singleton (hne i)

end WeilExistence

/-! ### Section 3: Equivalent Criteria for Orthogonal Bases -/

section PadicIntHelpers

variable {p : ℕ} [Fact p.Prime]

/-- An element `a : ℤ_[p]` has norm equal to `1` in `ℚ_[p]` iff `p ∤ a` in `ℤ_[p]`. -/
theorem padicInt_norm_eq_one_iff_not_dvd (a : ℤ_[p]) :
    ‖(a : ℚ_[p])‖ = 1 ↔ ¬ (p : ℤ_[p]) ∣ a := by
  rw [← PadicInt.norm_def, ← PadicInt.norm_lt_one_iff_dvd]
  have hle : ‖a‖ ≤ 1 := PadicInt.norm_le_one a
  exact ⟨fun h hlt => ne_of_lt hlt h, fun h => lt_or_eq_of_le hle |>.resolve_left h⟩

/-- An element `a : ℤ_[p]` reduces to `0` in `ZMod p` iff `(p : ℤ_[p]) ∣ a`. -/
theorem padicInt_toZMod_eq_zero_iff_dvd (a : ℤ_[p]) :
    PadicInt.toZMod a = 0 ↔ (p : ℤ_[p]) ∣ a := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits, PadicInt.norm_lt_one_iff_dvd]

end PadicIntHelpers

section EquivalentCriteria

variable (p : ℕ) [Fact p.Prime]
variable {V : Type*} [NormedAddCommGroup V] [IsUltrametricDist V] [NormedSpace ℚ_[p] V]

omit [IsUltrametricDist V] in
/-- Lemma 3.1 (`\label{le-1.1}`, general finite index): a `ℚ_[p]`-basis `b` of `V` is an
orthogonal basis iff `‖∑ i, a i • b i‖ = max_i ‖a i • b i‖` holds for all `a : ι → ℤ_[p]`
with at least one `a i ∉ p ℤ_[p]` (`¬ (p : ℤ_[p]) ∣ a i`). -/
theorem lemma_3_1_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ_[p] V) :
    IsOrthogonalBasis p b ↔
      ∀ a : ι → ℤ_[p], (∃ i, ¬ (p : ℤ_[p]) ∣ a i) →
        ‖∑ i, (a i : ℚ_[p]) • b i‖ =
          ((Finset.univ.sup (fun i => ‖(a i : ℚ_[p]) • b i‖₊) : ℝ≥0) : ℝ) := by
  constructor
  · intro hb a _
    exact hb.2.2 (fun i => (a i : ℚ_[p]))
  · intro h
    refine ⟨b.linearIndependent, b.span_eq, fun c => ?_⟩
    classical
    by_cases hc_all : ∀ i, c i = 0
    · simp only [hc_all, zero_smul, Finset.sum_const_zero, norm_zero, nnNorm_zero]
      symm
      rw [NNReal.coe_eq_zero]
      exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) zero_le
    · push Not at hc_all
      let S := Finset.univ.filter (fun i => c i ≠ 0)
      have hS : S.Nonempty := by
        rcases hc_all with ⟨i₀, hi₀⟩
        exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
      obtain ⟨i₀, hi₀S, hi₀_max⟩ := S.exists_max_image (fun i => ‖c i‖) hS
      have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
      have hmax_all : ∀ i, ‖c i‖ ≤ ‖c i₀‖ := by
        intro i
        by_cases hci : c i = 0
        · rw [hci, norm_zero]
          exact norm_nonneg _
        · exact hi₀_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩)
      set s : ℤ := (c i₀).valuation
      have hnorm_ci₀ : ‖c i₀‖ = (p : ℝ) ^ (-s) := Padic.norm_eq_zpow_neg_valuation hci₀
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      have hd_le_one : ∀ i, ‖(p : ℚ_[p]) ^ (-s) * c i‖ ≤ 1 := by
        intro i
        rw [norm_mul, Padic.norm_p_zpow, neg_neg]
        calc
          (p : ℝ) ^ s * ‖c i‖ ≤ (p : ℝ) ^ s * ‖c i₀‖ :=
            mul_le_mul_of_nonneg_left (hmax_all i) (zpow_nonneg hp_pos.le s)
          _ = (p : ℝ) ^ s * (p : ℝ) ^ (-s) := by rw [hnorm_ci₀]
          _ = 1 := by rw [← zpow_add₀ (ne_of_gt hp_pos), add_neg_cancel, zpow_zero]
      let a : ι → ℤ_[p] := fun i => ⟨(p : ℚ_[p]) ^ (-s) * c i, hd_le_one i⟩
      have hai₀_norm : ‖(a i₀ : ℚ_[p])‖ = 1 := by
        change ‖(p : ℚ_[p]) ^ (-s) * c i₀‖ = 1
        rw [norm_mul, Padic.norm_p_zpow, neg_neg, hnorm_ci₀, ← zpow_add₀ (ne_of_gt hp_pos),
          add_neg_cancel, zpow_zero]
      have hex_ndvd : ∃ i, ¬ (p : ℤ_[p]) ∣ a i :=
        ⟨i₀, (padicInt_norm_eq_one_iff_not_dvd (a i₀)).mp hai₀_norm⟩
      have heq_a := h a hex_ndvd
      have hsum_rel : ∑ i, c i • b i = (p : ℚ_[p]) ^ s • ∑ i, (a i : ℚ_[p]) • b i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change c i • b i = (p : ℚ_[p]) ^ s • (((p : ℚ_[p]) ^ (-s) * c i) • b i)
        rw [smul_smul, ← mul_assoc, ← zpow_add₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
          add_neg_cancel, zpow_zero, one_mul]
      rw [hsum_rel, norm_smul, heq_a]
      rw [← coe_nnNorm, ← NNReal.coe_mul]
      congr 1
      have hterm_eq : ∀ i : ι, ‖(p : ℚ_[p]) ^ s‖₊ * ‖(a i : ℚ_[p]) • b i‖₊ = ‖c i • b i‖₊ := by
        intro i
        ext
        push_cast
        change ‖(p : ℚ_[p]) ^ s‖ * ‖((p : ℚ_[p]) ^ (-s) * c i) • b i‖ = ‖c i • b i‖
        rw [← norm_smul, smul_smul, ← mul_assoc,
          ← zpow_add₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
          add_neg_cancel, zpow_zero, one_mul]
      apply le_antisymm
      · have hps_ne : ‖(p : ℚ_[p]) ^ s‖₊ ≠ 0 :=
          nnNorm_ne_zero_iff.mpr
            (zpow_ne_zero s (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
        have hps_pos : (0 : ℝ≥0) < ‖(p : ℚ_[p]) ^ s‖₊ := pos_iff_ne_zero.mpr hps_ne
        rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hps_pos), ← mul_assoc,
          inv_mul_cancel₀ hps_ne, one_mul]
        refine Finset.sup_le fun i _ => ?_
        rw [← inv_mul_cancel_left₀ hps_ne ‖(a i : ℚ_[p]) • b i‖₊, hterm_eq i]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup (f := fun j => ‖c j • b j‖₊) (Finset.mem_univ i)) zero_le
      · refine Finset.sup_le fun i _ => ?_
        rw [← hterm_eq i]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup (f := fun j => ‖(a j : ℚ_[p]) • b j‖₊) (Finset.mem_univ i)) zero_le

omit [IsUltrametricDist V] in
/-- Lemma 3.1 (`\label{le-1.1}`): let `V` be a finite-dimensional normed vector space over `ℚ_[p]`
of dimension `n > 0` and `α : Module.Basis (Fin n) ℚ_[p] V`. Then `α` is an orthogonal basis of `V`
over `ℚ_[p]` iff `‖∑ i, a i • α i‖ = max_i ‖a i • α i‖` for all `a : Fin n → ℤ_[p]` with at least
one `a i ∈ ℤ_[p] \ p ℤ_[p]`. -/
theorem lemma_3_1 {n : ℕ} (hn : 0 < n) (α : Module.Basis (Fin n) ℚ_[p] V) :
    IsOrthogonalBasis p α ↔
      ∀ a : Fin n → ℤ_[p], (∃ i, ¬ (p : ℤ_[p]) ∣ a i) →
        ‖∑ i, (a i : ℚ_[p]) • α i‖ =
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
            (fun i => ‖(a i : ℚ_[p]) • α i‖) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [lemma_3_1_basis p α]
  refine forall_congr' fun a => imp_congr_right fun _ => ?_
  rw [coe_sup_nnnorm_eq_sup']

/-- Lemma 3.2 (`\label{le-1.2}`): let `V` be a finite-dimensional ultrametric normed vector space
over `ℚ_[p]` of dimension `n > 0`, and let `α : Module.Basis (Fin n) ℚ_[p] V` satisfy
`‖α i‖ = λ₁` for all `i`, where `λ₁ = ‖α ⟨0, hn⟩‖`. Then `α` is an orthogonal basis of `V` over
`ℚ_[p]` iff for all `a : Fin n → ℤ_[p]`, `‖∑ i, a i • α i‖ < λ₁` implies `(p : ℤ_[p]) ∣ a i`
for all `i`. -/
theorem lemma_3_2 {n : ℕ} (hn : 0 < n) (α : Module.Basis (Fin n) ℚ_[p] V)
    (heq_norm : ∀ i : Fin n, ‖α i‖ = ‖α ⟨0, hn⟩‖) :
    IsOrthogonalBasis p α ↔
      ∀ a : Fin n → ℤ_[p],
        ‖∑ i, (a i : ℚ_[p]) • α i‖ < ‖α ⟨0, hn⟩‖ → ∀ i, (p : ℤ_[p]) ∣ a i := by
  set i₀ : Fin n := ⟨0, hn⟩
  have _ : Nonempty (Fin n) := ⟨i₀⟩
  have hlam_pos : 0 < ‖α i₀‖ := norm_pos_iff.mpr (α.ne_zero i₀)
  constructor
  · intro hα a hlt i
    rw [hα.2.2 (fun j => (a j : ℚ_[p]))] at hlt
    have hi_le : ‖(a i : ℚ_[p]) • α i‖ ≤
        ((Finset.univ.sup (fun j => ‖(a j : ℚ_[p]) • α j‖₊) : ℝ≥0) : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun j => ‖(a j : ℚ_[p]) • α j‖₊) (Finset.mem_univ i)
    have hi_lt : ‖(a i : ℚ_[p]) • α i‖ < ‖α i₀‖ := lt_of_le_of_lt hi_le hlt
    rw [norm_smul, heq_norm i] at hi_lt
    have ha_lt_one : ‖a i‖ < 1 := by
      rw [PadicInt.norm_def]
      exact (mul_lt_iff_lt_one_left hlam_pos).mp hi_lt
    exact (PadicInt.norm_lt_one_iff_dvd (a i)).mp ha_lt_one
  · intro hcond
    rw [lemma_3_1_basis p α]
    intro a ⟨j, hj_ndvd⟩
    have hj_norm_one : ‖(a j : ℚ_[p])‖ = 1 :=
      (padicInt_norm_eq_one_iff_not_dvd (a j)).mpr hj_ndvd
    have hsup_eq : ((Finset.univ.sup (fun i => ‖(a i : ℚ_[p]) • α i‖₊) : ℝ≥0) : ℝ) = ‖α i₀‖ := by
      rw [coe_sup_nnnorm_eq_sup']
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ => ?_
        rw [norm_smul, heq_norm i, ← PadicInt.norm_def]
        exact mul_le_of_le_one_left hlam_pos.le (PadicInt.norm_le_one (a i))
      · have hj_val : ‖(a j : ℚ_[p]) • α j‖ = ‖α i₀‖ := by
          rw [norm_smul, hj_norm_one, one_mul, heq_norm j]
        rw [← hj_val]
        exact Finset.le_sup' (f := fun i => ‖(a i : ℚ_[p]) • α i‖) (Finset.mem_univ j)
    rw [hsup_eq]
    have hle : ‖∑ i, (a i : ℚ_[p]) • α i‖ ≤ ‖α i₀‖ := by
      rw [← hsup_eq]
      exact norm_sum_le_sup_nnnorm Finset.univ (fun i => (a i : ℚ_[p]) • α i)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact absurd (hcond a hlt j) hj_ndvd
    · exact heq

end EquivalentCriteria

section ResidueCriterion

/-- Given `x : K` and `π : Kˣ` with `‖x‖ = ‖(π : K) ^ s‖`, the rescaled element
`(π : K) ^ (-s) * x` lies in `𝒪[K]`; this defines its reduction in the residue field `𝓀[K]`. -/
def scaledResidue {K : Type*} [Field K] [ValuativeRel K] (π : Kˣ) (s : ℤ) (x : K) : 𝓀[K] := by
  classical
  exact if hx : (π : K) ^ (-s) * x ∈ 𝒪[K] then
    IsLocalRing.residue 𝒪[K] ⟨(π : K) ^ (-s) * x, hx⟩
  else 0

theorem scaledResidue_eq_residue {K : Type*} [Field K] [ValuativeRel K] {π : Kˣ} {s : ℤ} {x : K}
    (hx : (π : K) ^ (-s) * x ∈ 𝒪[K]) :
    scaledResidue π s x = IsLocalRing.residue 𝒪[K] ⟨(π : K) ^ (-s) * x, hx⟩ := by
  simp only [scaledResidue, hx, ↓reduceDIte]

variable (p : ℕ) [Fact p.Prime]
variable {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [ValuativeRel K] [ValuativeExtension ℚ_[p] K] [IsNonarchimedeanLocalField K]

include p in
omit [IsNonarchimedeanLocalField K] in
/-- When `‖x‖ ≤ ‖(π : K) ^ s‖`, `(π : K) ^ (-s) * x` belongs to `𝒪[K]`. -/
theorem pow_neg_mul_mem_integerRing {π : Kˣ} {s : ℤ} {x : K}
    (hx : ‖x‖ ≤ ‖(π : K) ^ s‖) : (π : K) ^ (-s) * x ∈ 𝒪[K] := by
  rw [mem_integerRing_iff_norm_le_one (p := p), norm_mul, zpow_neg, norm_inv, norm_zpow]
  have hpos : 0 < ‖(π : K)‖ ^ s := zpow_pos (norm_pos_iff.mpr π.ne_zero) s
  rw [← norm_zpow] at hpos
  rw [← norm_zpow]
  exact inv_mul_le_one_of_le₀ hx hpos.le

/-- Theorem 3.3 (`\label{th-1.3}`): let `K` be a finite extension of `ℚ_[p]` and `V` a
`ℚ_[p]`-subspace of `K` with `ℚ_[p]`-basis `α_1, ..., α_m` (`0 < m`) satisfying
`‖α_1‖ = ... = ‖α_m‖ = λ₁ = ‖π ^ s‖` for a uniformizer `π` of `K` and `s : ℤ`. Then `α` is an
orthogonal basis of `V` over `ℚ_[p]` iff the images `ᾱ_i` of `π ^ (-s) * α_i` in `𝓀[K]` are
linearly independent over `𝔽_p = ZMod p`. -/
theorem theorem_3_3 {V : Submodule ℚ_[p] K} {m : ℕ} (hm : 0 < m)
    (α : Module.Basis (Fin m) ℚ_[p] V)
    (heq_norm : ∀ i : Fin m, ‖(α i : K)‖ = ‖(α ⟨0, hm⟩ : K)‖)
    {π : Kˣ} (_hπ : TauCeti.IsUniformizer (K := K) π) {s : ℤ}
    (hs : ‖(π : K) ^ s‖ = ‖(α ⟨0, hm⟩ : K)‖) :
    IsOrthogonalBasis p α ↔
      (let _ := residueFieldAlgebraZMod p K
       LinearIndependent (ZMod p) (fun i => scaledResidue π s (α i : K))) := by
  have _ : IsUltrametricDist K := isUltrametricDist_of_padicExtension p K
  have _ : IsUltrametricDist V :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y =>
      IsUltrametricDist.norm_add_le_max (x : K) (y : K)
  set i₀ : Fin m := ⟨0, hm⟩
  have hmem_i : ∀ i : Fin m, (π : K) ^ (-s) * (α i : K) ∈ 𝒪[K] := fun i =>
    pow_neg_mul_mem_integerRing p (by rw [heq_norm i, hs])
  set βO : Fin m → 𝒪[K] := fun i => ⟨(π : K) ^ (-s) * (α i : K), hmem_i i⟩
  have hscaled : (fun i => scaledResidue π s (α i : K)) =
      fun i => IsLocalRing.residue 𝒪[K] (βO i) := by
    ext i
    exact scaledResidue_eq_residue (hmem_i i)
  rw [lemma_3_2 p hm α (fun i => heq_norm i), hscaled]
  dsimp only
  let _ := residueFieldAlgebraZMod p K
  rw [Fintype.linearIndependent_iff]
  have hπs_pos : 0 < ‖(π : K) ^ s‖ := by
    rw [norm_zpow]
    exact zpow_pos (norm_pos_iff.mpr π.ne_zero) s
  constructor
  · intro hcond g hg i
    have hsurj : ∀ j : Fin m, ∃ a : ℤ_[p], PadicInt.toZMod a = g j := fun j =>
      ZMod.ringHom_surjective PadicInt.toZMod (g j)
    choose a ha using hsurj
    have hterm_mem : ∀ j : Fin m, (a j : ℚ_[p]) • ((βO j : 𝒪[K]) : K) ∈ 𝒪[K] := fun j => by
      rw [mem_integerRing_iff_norm_le_one (p := p), norm_smul, ← PadicInt.norm_def]
      calc
        ‖a j‖ * ‖((βO j : 𝒪[K]) : K)‖ ≤ 1 * 1 :=
          mul_le_mul (PadicInt.norm_le_one (a j))
            ((mem_integerRing_iff_norm_le_one (p := p) _).mp (βO j).2)
            (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have hsum_mem : ∑ j : Fin m, (a j : ℚ_[p]) • ((βO j : 𝒪[K]) : K) ∈ 𝒪[K] :=
      sum_mem fun j _ => hterm_mem j
    have hres_sum : IsLocalRing.residue 𝒪[K]
        ⟨∑ j : Fin m, (a j : ℚ_[p]) • ((βO j : 𝒪[K]) : K), hsum_mem⟩ =
        ∑ j : Fin m, g j • IsLocalRing.residue 𝒪[K] (βO j) := by
      have hsum_O : (⟨∑ j : Fin m, (a j : ℚ_[p]) • ((βO j : 𝒪[K]) : K), hsum_mem⟩ : 𝒪[K]) =
          ∑ j : Fin m, ⟨(a j : ℚ_[p]) • ((βO j : 𝒪[K]) : K), hterm_mem j⟩ := by
        apply Subtype.ext
        simp
      rw [hsum_O, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [residue_smul_padicInt (p := p) (a j) (βO j) (hterm_mem j), ha j]
    rw [hg] at hres_sum
    have hnorm_lt_one : ‖∑ j : Fin m, (a j : ℚ_[p]) • ((βO j : 𝒪[K]) : K)‖ < 1 :=
      (residue_eq_zero_iff_norm_lt_one (p := p) _).mp hres_sum
    have hfactor : ∑ j : Fin m, (a j : ℚ_[p]) • ((βO j : 𝒪[K]) : K) =
        (π : K) ^ (-s) * ((∑ j : Fin m, (a j : ℚ_[p]) • α j : V) : K) := by
      rw [Submodule.coe_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (a j : ℚ_[p]) • ((π : K) ^ (-s) * (α j : K)) =
        (π : K) ^ (-s) * ((a j : ℚ_[p]) • (α j : K))
      rw [Algebra.smul_def, Algebra.smul_def]
      ring
    rw [hfactor, norm_mul, zpow_neg, norm_inv] at hnorm_lt_one
    have hlt_lam : ‖∑ j : Fin m, (a j : ℚ_[p]) • α j‖ < ‖α i₀‖ := by
      change ‖((∑ j : Fin m, (a j : ℚ_[p]) • α j : V) : K)‖ < ‖(α i₀ : K)‖
      rw [← hs, ← mul_one ‖(π : K) ^ s‖]
      exact (inv_mul_lt_iff₀ hπs_pos).mp hnorm_lt_one
    have hdvd : (p : ℤ_[p]) ∣ a i := hcond a hlt_lam i
    rw [← ha i]
    exact (padicInt_toZMod_eq_zero_iff_dvd (a i)).mpr hdvd
  · intro hli a hlt i
    have hlt_one : ‖(π : K) ^ (-s) * ((∑ j : Fin m, (a j : ℚ_[p]) • α j : V) : K)‖ < 1 := by
      rw [norm_mul, zpow_neg, norm_inv, hs]
      have hpos : 0 < ‖(α i₀ : K)‖ := hs ▸ hπs_pos
      rw [inv_mul_lt_iff₀ hpos, mul_one]
      exact hlt
    have hfactor : (π : K) ^ (-s) * ((∑ j : Fin m, (a j : ℚ_[p]) • α j : V) : K) =
        ∑ j : Fin m, (a j : ℚ_[p]) • ((βO j : 𝒪[K]) : K) := by
      rw [Submodule.coe_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (π : K) ^ (-s) * ((a j : ℚ_[p]) • (α j : K)) =
        (a j : ℚ_[p]) • ((π : K) ^ (-s) * (α j : K))
      rw [Algebra.smul_def, Algebra.smul_def]
      ring
    rw [hfactor] at hlt_one
    have hsum_mem : ∑ j : Fin m, (a j : ℚ_[p]) • ((βO j : 𝒪[K]) : K) ∈ 𝒪[K] :=
      (mem_integerRing_iff_norm_le_one (p := p) _).mpr hlt_one.le
    have hres_zero : IsLocalRing.residue 𝒪[K]
        ⟨∑ j : Fin m, (a j : ℚ_[p]) • ((βO j : 𝒪[K]) : K), hsum_mem⟩ = 0 :=
      (residue_eq_zero_iff_norm_lt_one (p := p) _).mpr hlt_one
    have hterm_mem : ∀ j : Fin m, (a j : ℚ_[p]) • ((βO j : 𝒪[K]) : K) ∈ 𝒪[K] := fun j => by
      rw [mem_integerRing_iff_norm_le_one (p := p), norm_smul, ← PadicInt.norm_def]
      calc
        ‖a j‖ * ‖((βO j : 𝒪[K]) : K)‖ ≤ 1 * 1 :=
          mul_le_mul (PadicInt.norm_le_one (a j))
            ((mem_integerRing_iff_norm_le_one (p := p) _).mp (βO j).2)
            (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have hsum_res : ∑ j : Fin m, PadicInt.toZMod (a j) • IsLocalRing.residue 𝒪[K] (βO j) = 0 := by
      rw [← hres_zero]
      have hsum_O : (⟨∑ j : Fin m, (a j : ℚ_[p]) • ((βO j : 𝒪[K]) : K), hsum_mem⟩ : 𝒪[K]) =
          ∑ j : Fin m, ⟨(a j : ℚ_[p]) • ((βO j : 𝒪[K]) : K), hterm_mem j⟩ := by
        apply Subtype.ext
        simp
      rw [hsum_O, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (residue_smul_padicInt (p := p) (a j) (βO j) (hterm_mem j)).symm
    have hzero_i : PadicInt.toZMod (a i) = 0 := hli (fun j => PadicInt.toZMod (a j)) hsum_res i
    exact (padicInt_toZMod_eq_zero_iff_dvd (a i)).mp hzero_i

/-- Remark 3.4: in a totally ramified extension `K/ℚ_[p]`, the residue field has degree `1` over
`𝔽_p`, so any two vectors at distinct indices in an orthogonal basis of any subspace `V ⊆ K`
necessarily have distinct norms (two equal-norm vectors cannot be extended to an orthogonal basis
of `V` over `ℚ_[p]`). -/
theorem remark_3_4 (hram : TauCeti.IsTotallyRamified ℚ_[p] K)
    {V : Submodule ℚ_[p] K} {ι : Type*} [Fintype ι] {α : ι → V}
    (hα : IsOrthogonalBasis p α) {i j : ι} (hij : i ≠ j) :
    ‖(α i : K)‖ ≠ ‖(α j : K)‖ := by
  intro heq
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let π : Kˣ := Units.mk0 (ϖ : K) (fun h => hϖ.ne_zero (Subtype.ext h))
  have hπ : TauCeti.IsUniformizer (K := K) π :=
    (TauCeti.isUniformizer_iff_exists_irreducible (K := K) π).mpr ⟨ϖ, hϖ, rfl⟩
  have hαi_ne : (α i : K) ≠ 0 := Submodule.coe_eq_zero.not.mpr (hα.ne_zero p i)
  obtain ⟨s, hs⟩ := exists_zpow_uniformizer_norm_eq (p := p) hπ hαi_ne
  let pair : Fin 2 → K := ![((α i : V) : K), ((α j : V) : K)]
  have hpair_orth : IsOrthogonalFamily p pair := by
    have hfam : IsOrthogonalFamily p (fun k : ι => (α k : K)) := hα.isOrthogonalFamily_coe p
    have hinj : Function.Injective (![i, j] : Fin 2 → ι) := by
      intro a b hab
      fin_cases a
      · fin_cases b
        · rfl
        · exact absurd (by simpa using hab) hij
      · fin_cases b
        · exact absurd (by simpa using hab) hij.symm
        · rfl
    have hpair_eq : pair = (fun k : ι => (α k : K)) ∘ ![i, j] := by
      ext l
      fin_cases l
      · rfl
      · rfl
    refine ⟨hpair_eq ▸ hfam.1.comp ![i, j] hinj, fun c => ?_⟩
    classical
    let c' : ι → ℚ_[p] := fun k => if k = i then c 0 else if k = j then c 1 else 0
    have hsum_eq : ∑ l : Fin 2, c l • pair l = ∑ k : ι, c' k • (α k : K) := by
      rw [Fin.sum_univ_two]
      have hsub : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun k _ hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [c', hk.1, hk.2])]
      rw [Finset.sum_pair hij]
      simp [pair, c', hij.symm]
    rw [hsum_eq, hfam.2 c']
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      by_cases hki : k = i
      · subst hki
        simpa [c', pair] using
          Finset.le_sup (f := fun l : Fin 2 => ‖c l • pair l‖₊) (Finset.mem_univ 0)
      · by_cases hkj : k = j
        · subst hkj
          simpa [c', pair, hki] using
            Finset.le_sup (f := fun l : Fin 2 => ‖c l • pair l‖₊) (Finset.mem_univ 1)
        · simp [c', hki, hkj]
    · refine Finset.sup_le fun l _ => ?_
      fin_cases l
      · simpa [c', pair] using
          Finset.le_sup (f := fun k : ι => ‖c' k • (α k : K)‖₊) (Finset.mem_univ i)
      · simpa [c', pair, hij.symm] using
          Finset.le_sup (f := fun k : ι => ‖c' k • (α k : K)‖₊) (Finset.mem_univ j)
  let W2 : Submodule ℚ_[p] K := Submodule.span ℚ_[p] (Set.range pair)
  let β2 : Fin 2 → W2 := fun l => ⟨pair l, Submodule.subset_span (Set.mem_range_self l)⟩
  have hβ2_orth : IsOrthogonalBasis p β2 := hpair_orth.isOrthogonalBasis_span p
  let b2 : Module.Basis (Fin 2) ℚ_[p] W2 := hβ2_orth.toBasis p
  have hb2_orth : IsOrthogonalBasis p b2 := by
    rw [IsOrthogonalBasis.coe_toBasis]
    exact hβ2_orth
  have hb2_eq : ∀ l : Fin 2, ‖(b2 l : K)‖ = ‖(b2 ⟨0, by decide⟩ : K)‖ := by
    intro l
    fin_cases l
    · rfl
    · simpa [b2, β2, pair] using heq.symm
  have hs2 : ‖(π : K) ^ s‖ = ‖(b2 ⟨0, by decide⟩ : K)‖ := by
    simpa [b2, β2, pair] using hs
  have hres_li := (theorem_3_3 p (by decide : 0 < 2) b2 hb2_eq hπ hs2).mp hb2_orth
  have hf1 : TauCeti.inertiaDegree ℚ_[p] K = 1 :=
    (TauCeti.isTotallyRamified_iff_inertiaDegree_eq_one ℚ_[p] K).mp hram
  have hdim : (let _ := residueFieldAlgebraZMod p K
               Module.finrank (ZMod p) 𝓀[K]) = 1 := by
    rw [finrank_zmod_residueField (p := p) (K := K), hf1]
  let _ := residueFieldAlgebraZMod p K
  have hcard_le := hres_li.fintype_card_le_finrank
  rw [Fintype.card_fin, hdim] at hcard_le
  omega

end ResidueCriterion

end Papers.arxiv_2410_17982
