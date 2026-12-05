module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaesun Shin, Eunjoo Jeon, Taewon Cho,
   Namkyeong Cho, Youngjune Gwon, "Line Graph Vietoris-Rips Persistence Diagram for Topological
   Graph Representation Learning", arXiv:2412.17468 (v1), https://arxiv.org/abs/2412.17468v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Papers.arxiv_2412_17468.LineGraphConstruction

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Logic.Encodable.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Line Graph GIN and Sigmoid Neural Network Realizations of Algorithm 1

This module formalizes the neural network and Graph Isomorphism Network (GIN) realization theorems
for Algorithm 1 (Sections 5.2–5.3) of Shin, Jeon, Cho, Cho, and Gwon (*Line Graph Vietoris-Rips
Persistence Diagram for Topological Graph Representation Learning*, `arXiv:2412.17468v1`), under
standard Lean axioms:

1. **Countable-universe 1-layer line-graph GIN realization on `lgvrEdgeFiltration`**:
   `exists_algo1_params_countable` proves that for any feature dimension `N : ℕ`, countable
   node-feature set `χ : Set (Fin N → ℝ)`, and threshold `δ ∈ (0, 1 / 2)`, there exist a feature
   perturbation `m`, scalar `η > 0`, 1-layer line-graph GIN parameters `(ε₁, mlp₁)` on $L_G$,
   `[0, 1]`-valued 1-layer line-graph GIN parameters `(ε₂, mlp₂)` on $L_{K_V}$, and an injective
   edge filtration `ef : Sym2 χ → (0, δ)` such that `lgvrEdgeFiltration` assigns `ef` to actual
   edges of `G`, `1` to virtual edges outside `G`, and achieves `lgvrLoss G c_tilde ≤ δ ^ 2`
   across all finite graphs of arbitrary finite order.
2. **Bounded-size genuine `Real.sigmoid` `ANN` + 1-layer GIN realization**:
   `exists_singleHiddenLayerVec_sigmoid_approx_finite` and `exists_algo1_sigmoid_ann_finite`
   construct single-hidden-layer `Real.sigmoid`-activated `NeuralNetwork.ANN` networks realizing
   `m`, `mlp₁`, and `mlp₂` inside `lgvrEdgeFiltration` uniformly over all graphs of order `≤ B`
   with colors in any finite feature set `χ`.

## Main declarations

- `Papers.arxiv_2412_17468.exists_algo1_params_countable`.
- `Papers.arxiv_2412_17468.exists_singleHiddenLayerVec_sigmoid_approx_finite`.
- `Papers.arxiv_2412_17468.exists_algo1_sigmoid_ann_finite`.

## Source correspondence

From `main.tex` (`arXiv:2412.17468v1`):

- Section 5.2–5.3, MLP and 1-layer line-graph GIN realizations of Algorithm 1 on
  `lgvrEdgeFiltration`: `exists_algo1_params_countable`,
  `exists_singleHiddenLayerVec_sigmoid_approx_finite`, `exists_algo1_sigmoid_ann_finite`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2412_17468

/-! ### Countable-Universe 1-Layer GIN Realization on `lgvrEdgeFiltration` -/

section CountableRealization

private lemma countable_multiset {α : Type*} [Countable α] : Countable (Multiset α) := by
  have : Encodable α := Encodable.ofCountable α
  have : Countable (List α) := Encodable.countable
  exact Function.Surjective.countable Quot.exists_rep

private lemma exists_real_notMem_countable {S : Set ℝ} (hS : S.Countable) :
    ∃ r : ℝ, r ∉ S := by
  by_contra! hall
  have huniv : (Set.Ioi (0 : ℝ)).Countable := hS.mono fun x _ ↦ hall x
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioi_real] at huniv
  exact Cardinal.aleph0_lt_continuum.not_ge huniv

private lemma exists_gin1_eps_countable {N : ℕ} {χ : Set (Fin N → ℝ)} [Countable χ]
    (φ : Sym2 χ → (Fin (2 * N) → ℝ)) (hφ : Function.Injective φ) :
    ∃ ε₁ : ℝ, ∀ (p₁ p₂ : Sym2 χ) (M₁ M₂ : Multiset (Sym2 χ)),
      (1 + ε₁) • φ p₁ + (M₁.map φ).sum = (1 + ε₁) • φ p₂ + (M₂.map φ).sum →
        p₁ = p₂ := by
  classical
  have : Countable (Sym2 χ) := (Sym2.mk_surjective (α := χ)).countable
  have : Countable (Multiset (Sym2 χ)) := countable_multiset
  let D := {q : Sym2 χ × Multiset (Sym2 χ) × Sym2 χ × Multiset (Sym2 χ) // q.1 ≠ q.2.2.1}
  let j : D → Fin (2 * N) := fun q ↦ Classical.choose (Function.ne_iff.mp (hφ.ne q.2))
  have hj : ∀ q : D, φ q.1.1 (j q) ≠ φ q.1.2.2.1 (j q) :=
    fun q ↦ Classical.choose_spec (Function.ne_iff.mp (hφ.ne q.2))
  let bad : D → ℝ := fun q ↦
    ((q.1.2.2.2.map φ).sum (j q) - (q.1.2.1.map φ).sum (j q)) /
      (φ q.1.1 (j q) - φ q.1.2.2.1 (j q)) - 1
  obtain ⟨ε₁, hε₁⟩ := exists_real_notMem_countable (Set.countable_range bad)
  refine ⟨ε₁, fun p₁ p₂ M₁ M₂ heq ↦ ?_⟩
  by_contra hne
  let q : D := ⟨(p₁, M₁, p₂, M₂), hne⟩
  have hcoord : (1 + ε₁) * φ p₁ (j q) + (M₁.map φ).sum (j q) =
      (1 + ε₁) * φ p₂ (j q) + (M₂.map φ).sum (j q) := by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun heq (j q)
  have hsub_ne : φ p₁ (j q) - φ p₂ (j q) ≠ 0 := sub_ne_zero.mpr (hj q)
  apply hε₁
  refine ⟨q, ?_⟩
  dsimp [bad, q]
  rw [sub_eq_iff_eq_add, div_eq_iff hsub_ne]
  linarith

private lemma nat_add_nat_mul_sqrt_two_inj {k₁ a₁ k₂ a₂ : ℕ}
    (h : (k₁ : ℝ) + (a₁ : ℝ) * Real.sqrt 2 = (k₂ : ℝ) + (a₂ : ℝ) * Real.sqrt 2) :
    k₁ = k₂ ∧ a₁ = a₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    have hsub : (a₁ : ℝ) - (a₂ : ℝ) ≠ 0 :=
      sub_ne_zero.mpr fun hc ↦ hne (Nat.cast_injective hc)
    have hsqrt : Real.sqrt 2 = ((k₂ : ℝ) - (k₁ : ℝ)) / ((a₁ : ℝ) - (a₂ : ℝ)) := by
      rw [eq_div_iff hsub]
      linarith
    apply irrational_sqrt_two
    refine ⟨((k₂ : ℚ) - (k₁ : ℚ)) / ((a₁ : ℚ) - (a₂ : ℚ)), ?_⟩
    push_cast
    exact hsqrt.symm
  subst ha
  exact ⟨Nat.cast_injective (add_right_cancel h), rfl⟩

/-- **General Countable-Universe Algorithm 1 Realization on `lgvrEdgeFiltration`**: for any
feature dimension `N : ℕ`, countable node-feature set `χ : Set (Fin N → ℝ)`, and threshold
`δ ∈ (0, 1 / 2)`, there exist `m`, `η > 0`, 1-layer line-graph GIN parameters `(ε₁, mlp₁)` on
`L_G`, `[0, 1]`-valued 1-layer line-graph GIN parameters `(ε₂, mlp₂)` on `L_{K_V}`, and an
injective edge filtration `ef : Sym2 χ → (0, δ)` such that for every finite graph `G` (of
arbitrary finite order) and coloring `C : V → χ`, `lgvrEdgeFiltration G C m η ε₁ mlp₁ ε₂ mlp₂`
assigns `ef` to actual edges of `G`, `1` to virtual edges outside `G`, and achieves
`lgvrLoss G c_tilde ≤ δ ^ 2`. -/
theorem exists_algo1_params_countable.{u} {N : ℕ}
    (χ : Set (Fin N → ℝ)) [Countable χ] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ (m : (Fin N → ℝ) → (Fin N → ℝ)) (η ε₁ : ℝ)
      (mlp₁ : (Fin (2 * N) → ℝ) → (Fin 1 → ℝ))
      (ε₂ : ℝ) (mlp₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (ef : Sym2 χ → ℝ),
      0 < η ∧
      (∀ z, mlp₂ z 0 ∈ Set.Icc (0 : ℝ) 1) ∧
      Function.Injective ef ∧
      (∀ p, 0 < ef p ∧ ef p < δ) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (C : V → (Fin N → ℝ)) (hC : ∀ v, C v ∈ χ),
        let c_tilde := lgvrEdgeFiltration G C m η ε₁ mlp₁ ε₂ mlp₂
        (∀ e : G.edgeSet,
          c_tilde (completeLineEmbedding G e) = ef (coloredEdgeSub G C hC e) ∧
          c_tilde (completeLineEmbedding G e) ∈ Set.Ioo 0 δ) ∧
        (∀ e : (⊤ : SimpleGraph V).edgeSet,
          e ∉ Set.range (completeLineEmbedding G) → c_tilde e = 1) ∧
        lgvrLoss G c_tilde ≤ δ ^ 2 := by
  classical
  obtain ⟨m, η, hη_pos, _, _, hinj_vec⟩ := lem_injectivity χ
  have : Countable (Sym2 χ) := (Sym2.mk_surjective (α := χ)).countable
  obtain ⟨code, hcode_inj⟩ := Countable.exists_injective_nat (Sym2 χ)
  let ef : Sym2 χ → ℝ := fun p ↦ δ * ((code p : ℝ) + 1) / ((code p : ℝ) + 2)
  have hef_bounds : ∀ p : Sym2 χ, 0 < ef p ∧ ef p < δ := fun p ↦ by
    have hcp : (0 : ℝ) ≤ (code p : ℝ) := Nat.cast_nonneg _
    exact ⟨div_pos (mul_pos hδ.1 (by linarith)) (by linarith),
      (div_lt_iff₀ (by linarith)).mpr (by nlinarith [hδ.1])⟩
  have hef_inj : Function.Injective ef := fun p q heq ↦ by
    have hcp : (0 : ℝ) ≤ (code p : ℝ) := Nat.cast_nonneg _
    have hcq : (0 : ℝ) ≤ (code q : ℝ) := Nat.cast_nonneg _
    have hdiv : ((code p : ℝ) + 1) / ((code p : ℝ) + 2) =
        ((code q : ℝ) + 1) / ((code q : ℝ) + 2) :=
      mul_left_cancel₀ hδ.1.ne' (by simpa [ef, mul_div_assoc] using heq)
    rw [div_eq_div_iff (by linarith) (by linarith)] at hdiv
    exact hcode_inj (Nat.cast_injective (by linarith : (code p : ℝ) = (code q : ℝ)))
  let φ : Sym2 χ → (Fin (2 * N) → ℝ) := fun p ↦ phiMapVec m η (p.map Subtype.val)
  have hφ_inj : Function.Injective φ := fun p q heq ↦
    Sym2.map.injective Subtype.val_injective <|
      hinj_vec (fun z hz ↦ let ⟨w, _, hw⟩ := Sym2.mem_map.mp hz; hw ▸ w.2)
        (fun z hz ↦ let ⟨w, _, hw⟩ := Sym2.mem_map.mp hz; hw ▸ w.2) heq
  obtain ⟨ε₁, hε₁_sep⟩ := exists_gin1_eps_countable φ hφ_inj
  let mlp₁ : (Fin (2 * N) → ℝ) → (Fin 1 → ℝ) := fun v ↦
    if hv : ∃ q : Sym2 χ × Multiset (Sym2 χ), (1 + ε₁) • φ q.1 + (q.2.map φ).sum = v then
      fun _ ↦ ((code (Classical.choose hv).1 : ℝ) + 1)
    else 0
  have hmlp₁_spec : ∀ (p : Sym2 χ) (M : Multiset (Sym2 χ)),
      mlp₁ ((1 + ε₁) • φ p + (M.map φ).sum) = fun _ ↦ ((code p : ℝ) + 1) := fun p M ↦ by
    have hv : ∃ q : Sym2 χ × Multiset (Sym2 χ),
        (1 + ε₁) • φ q.1 + (q.2.map φ).sum = (1 + ε₁) • φ p + (M.map φ).sum := ⟨(p, M), rfl⟩
    dsimp [mlp₁]; split_ifs
    rw [hε₁_sep (Classical.choose hv).1 p (Classical.choose hv).2 M (Classical.choose_spec hv)]
  let ε₂ : ℝ := Real.sqrt 2 - 1
  let mlp₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun z ↦
    if hz : ∃ q : ℕ × Sym2 χ, (q.1 : ℝ) + ((code q.2 + 1 : ℕ) : ℝ) * Real.sqrt 2 = z 0 then
      fun _ ↦ ef (Classical.choose hz).2
    else
      fun _ ↦ 1
  have hmlp₂_icc : ∀ z : Fin 1 → ℝ, mlp₂ z 0 ∈ Set.Icc (0 : ℝ) 1 := fun z ↦ by
    dsimp [mlp₂]; split_ifs with hz
    · have hb := hef_bounds (Classical.choose hz).2
      exact ⟨hb.1.le, by linarith [hb.2, hδ.2]⟩
    · exact ⟨zero_le_one, le_rfl⟩
  refine ⟨m, η, ε₁, mlp₁, ε₂, mlp₂, ef, hη_pos, hmlp₂_icc, hef_inj, hef_bounds,
    fun {V} _ _ G _ C hC ↦ ?_⟩
  dsimp only
  let X₁ := ginNodeLayer G.lineGraph ε₁ mlp₁ (tPhiVec G C m η)
  have htphi_eq : ∀ e : G.edgeSet, tPhiVec G C m η e = φ (coloredEdgeSub G C hC e) :=
    fun e ↦ congrArg (phiMapVec m η) (map_subtype_coloredEdgeSub G C hC e).symm
  have hX₁_eq : ∀ e : G.edgeSet,
      X₁ e = fun _ ↦ ((code (coloredEdgeSub G C hC e) : ℝ) + 1) := fun e ↦ by
    dsimp only [X₁]
    rw [ginNodeLayer_apply, htphi_eq e]
    have hsum : ∑ e' ∈ G.lineGraph.neighborFinset e, tPhiVec G C m η e' =
        (((G.lineGraph.neighborFinset e).val.map (coloredEdgeSub G C hC)).map φ).sum := by
      rw [Finset.sum, Multiset.map_map]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun e' _ ↦ htphi_eq e')
    rw [hsum]
    exact hmlp₁_spec (coloredEdgeSub G C hC e)
      ((G.lineGraph.neighborFinset e).val.map (coloredEdgeSub G C hC))
  let X₀ := zeroPadLineColor G X₁
  let natVal : (⊤ : SimpleGraph V).edgeSet → ℕ := fun e' ↦
    if h : e'.1 ∈ G.edgeSet then code (coloredEdgeSub G C hC ⟨e'.1, h⟩) + 1 else 0
  have hX₀_val : ∀ e' : (⊤ : SimpleGraph V).edgeSet, X₀ e' 0 = (natVal e' : ℝ) := fun e' ↦ by
    dsimp [X₀, natVal]
    rw [zeroPadLineColor_def]
    split_ifs with h
    · rw [hX₁_eq ⟨e'.1, h⟩]; push_cast; rfl
    · simp
  have hsum_nat : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      (∑ e' ∈ (⊤ : SimpleGraph V).lineGraph.neighborFinset e, X₀ e') 0 =
        ((∑ e' ∈ (⊤ : SimpleGraph V).lineGraph.neighborFinset e, natVal e' : ℕ) : ℝ) := fun e ↦ by
    rw [Finset.sum_apply, Nat.cast_sum]
    exact Finset.sum_congr rfl fun e' _ ↦ hX₀_val e'
  have hact_eq : ∀ e₀ : G.edgeSet,
      lgvrEdgeFiltration G C m η ε₁ mlp₁ ε₂ mlp₂ (completeLineEmbedding G e₀) =
        ef (coloredEdgeSub G C hC e₀) := fun e₀ ↦ by
    let e := completeLineEmbedding G e₀
    let p₀ := coloredEdgeSub G C hC e₀
    let K_e : ℕ := ∑ e' ∈ (⊤ : SimpleGraph V).lineGraph.neighborFinset e, natVal e'
    rw [lgvrEdgeFiltration_apply, ginNodeLayer_apply]
    change mlp₂ ((1 + ε₂) • X₀ e + ∑ e' ∈ (⊤ : SimpleGraph V).lineGraph.neighborFinset e, X₀ e') 0 =
      ef p₀
    set Z : Fin 1 → ℝ :=
      (1 + ε₂) • X₀ e + ∑ e' ∈ (⊤ : SimpleGraph V).lineGraph.neighborFinset e, X₀ e'
    have hZ0 : Z 0 = (K_e : ℝ) + ((code p₀ + 1 : ℕ) : ℝ) * Real.sqrt 2 := by
      have hX₀_e : X₀ e 0 = ((code p₀ + 1 : ℕ) : ℝ) := by
        change zeroPadLineColor G X₁ (completeLineEmbedding G e₀) 0 = _
        rw [zeroPadLineColor_completeLineEmbedding, hX₁_eq e₀]
        push_cast; rfl
      simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hX₀_e, hsum_nat e, K_e, ε₂]
      ring
    dsimp [mlp₂]
    split_ifs with hz
    · have hspec : ((Classical.choose hz).1 : ℝ) +
          ((code (Classical.choose hz).2 + 1 : ℕ) : ℝ) * Real.sqrt 2 =
          (K_e : ℝ) + ((code p₀ + 1 : ℕ) : ℝ) * Real.sqrt 2 :=
        (Classical.choose_spec hz).trans hZ0
      have hcode_eq : code (Classical.choose hz).2 + 1 = code p₀ + 1 :=
        (nat_add_nat_mul_sqrt_two_inj hspec).2
      rw [hcode_inj (Nat.succ.inj hcode_eq)]
    · exact False.elim (hz ⟨(K_e, p₀), hZ0.symm⟩)
  have hvirt_eq : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      e ∉ Set.range (completeLineEmbedding G) →
        lgvrEdgeFiltration G C m η ε₁ mlp₁ ε₂ mlp₂ e = 1 := fun e he ↦ by
    let K_e : ℕ := ∑ e' ∈ (⊤ : SimpleGraph V).lineGraph.neighborFinset e, natVal e'
    rw [lgvrEdgeFiltration_apply, ginNodeLayer_apply]
    change mlp₂ ((1 + ε₂) • X₀ e + ∑ e' ∈ (⊤ : SimpleGraph V).lineGraph.neighborFinset e, X₀ e') 0 =
      1
    set Z : Fin 1 → ℝ :=
      (1 + ε₂) • X₀ e + ∑ e' ∈ (⊤ : SimpleGraph V).lineGraph.neighborFinset e, X₀ e'
    have hZ0 : Z 0 = (K_e : ℝ) + ((0 : ℕ) : ℝ) * Real.sqrt 2 := by
      have hX₀_e : X₀ e = 0 := zeroPadLineColor_of_not_mem_range G X₁ he
      simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hX₀_e, Pi.zero_apply, mul_zero,
        zero_add, hsum_nat e, K_e, Nat.cast_zero]
      ring
    dsimp [mlp₂]
    split_ifs with hz
    · obtain ⟨q, hq⟩ := hz
      have hzero : code q.2 + 1 = 0 := (nat_add_nat_mul_sqrt_two_inj (hq.trans hZ0)).2
      exact False.elim (Nat.succ_ne_zero _ hzero)
    · rfl
  refine ⟨fun e ↦ ⟨hact_eq e, by rw [hact_eq e]; exact hef_bounds _⟩, hvirt_eq, ?_⟩
  refine lgvrLoss_le_of_bounds G _ (fun e he ↦ ?_) (fun e he ↦ ?_)
  · obtain ⟨e', rfl⟩ := he
    rw [hact_eq e', abs_of_pos (hef_bounds _).1]
    exact (hef_bounds _).2.le
  · rw [hvirt_eq e he, sub_self, abs_zero]
    exact hδ.1.le

end CountableRealization

/-! ### Bounded-Size Sigmoid Neural Network and 1-Layer GIN Realization -/

section SigmoidRealization

private lemma continuousOn_of_finite {E : Type*} [MetricSpace E] {K : Set E}
    (hK : K.Finite) (f : E → ℝ) : ContinuousOn f K := by
  classical
  rw [Metric.continuousOn_iff]
  intro x _ ε hε
  let s : Finset E := hK.toFinset.erase x
  by_cases hne : s.Nonempty
  · refine ⟨s.inf' hne (fun y ↦ dist y x),
      (Finset.lt_inf'_iff hne).mpr fun y hy ↦ dist_pos.mpr (Finset.mem_erase.mp hy).1,
      fun y hy hd ↦ ?_⟩
    have hyx : y = x := by_contra fun h ↦ hd.not_ge <|
      Finset.inf'_le (f := fun z ↦ dist z x) (Finset.mem_erase.mpr ⟨h, hK.mem_toFinset.mpr hy⟩)
    subst hyx; simp [hε]
  · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
    have hyx : y = x := by_contra fun h ↦ hne ⟨y, Finset.mem_erase.mpr ⟨h, hK.mem_toFinset.mpr hy⟩⟩
    subst hyx; simp [hε]

/-- **Vector-Valued Cybenko Approximation on Finite Sets**: for any input dimension `d_in`,
output dimension `d_out`, finite set `K : Set (Fin d_in → ℝ)`, target map
`g : (Fin d_in → ℝ) → (Fin d_out → ℝ)`, and tolerance `τ > 0`, there exists a single-hidden-layer
`Real.sigmoid`-activated `NeuralNetwork.ANN` `Φ` of depth `2` uniformly approximating `g` on `K`
within `< τ` in every coordinate. -/
theorem exists_singleHiddenLayerVec_sigmoid_approx_finite {d_in d_out : ℕ}
    {K : Set (Fin d_in → ℝ)} (hK : K.Finite)
    (g : (Fin d_in → ℝ) → (Fin d_out → ℝ)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d_in) (hout : Φ.outDim = d_out),
      Φ.length = 2 ∧
      ∀ x ∈ K, ∀ j : Fin d_out, |Φ.realizeAt Real.sigmoid hin hout x j - g x j| < τ := by
  classical
  let toE : (Fin d_in → ℝ) → EuclideanSpace ℝ (Fin d_in) := fun x ↦ WithLp.toLp 2 x
  let KE : Set (EuclideanSpace ℝ (Fin d_in)) := toE '' K
  have hKE_fin : KE.Finite := hK.image toE
  have hKE_comp : IsCompact KE := hKE_fin.isCompact
  have hcoord : ∀ j : Fin d_out,
      ∃ (H : ℕ) (W₁ : Matrix (Fin H) (Fin d_in) ℝ) (b₁ w₂ : Fin H → ℝ) (b₂ : ℝ),
        ∀ x ∈ K,
          |(NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realize Real.sigmoid x 0 - g x j| <
            τ := by
    intro j
    obtain ⟨H, W₁, b₁, w₂, b₂, happrox⟩ :=
      NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact hKE_comp
        (continuousOn_of_finite hKE_fin fun z ↦ g z.ofLp j) hτ
    refine ⟨H, W₁, b₁, w₂, b₂, fun x hx ↦ ?_⟩
    have h0 := happrox (toE x) ⟨x, hx, rfl⟩
    rw [NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer] at h0
    exact h0
  choose H W₁ b₁ w₂ b₂ happrox using hcoord
  let Htot : ℕ := ∑ j : Fin d_out, H j
  let e : (Σ j : Fin d_out, Fin (H j)) ≃ Fin Htot := finSigmaFinEquiv
  let W₁_tot : Matrix (Fin Htot) (Fin d_in) ℝ :=
    Matrix.of fun idx i ↦ W₁ (e.symm idx).1 (e.symm idx).2 i
  let b₁_tot : Fin Htot → ℝ := fun idx ↦ b₁ (e.symm idx).1 (e.symm idx).2
  let W₂_tot : Matrix (Fin d_out) (Fin Htot) ℝ := Matrix.of fun j idx ↦
    if h : (e.symm idx).1 = j then w₂ j ((e.symm idx).2.cast (congrArg H h)) else 0
  let Φ : NeuralNetwork.ANN := NeuralNetwork.ANN.mk d_in d_out
    (NeuralNetwork.ANNChain.cons ⟨W₁_tot, b₁_tot⟩ (NeuralNetwork.ANNChain.single ⟨W₂_tot, b₂⟩))
  refine ⟨Φ, rfl, rfl, rfl, fun x hx j ↦ ?_⟩
  have hreal : Φ.realizeAt Real.sigmoid rfl rfl x j =
      (NeuralNetwork.ANN.singleHiddenLayer (W₁ j) (b₁ j) (w₂ j) (b₂ j)).realize
        Real.sigmoid x 0 := by
    rw [NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_singleHiddenLayer]
    change ∑ idx : Fin Htot,
        (W₂_tot : Fin d_out → Fin Htot → ℝ) j idx *
          Real.sigmoid ((W₁_tot.mulVec x) idx + b₁_tot idx) + b₂ j = _
    congr 1; rw [← Equiv.sum_comp e, ← Finset.univ_sigma_univ, Finset.sum_sigma,
      Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have he_symm := e.symm_apply_apply ⟨j, k⟩
      have hrow : ∀ i, W₁_tot (e ⟨j, k⟩) i = W₁ j k i := fun i ↦ by dsimp [W₁_tot]; rw [he_symm]
      have hbias : b₁_tot (e ⟨j, k⟩) = b₁ j k := by dsimp [b₁_tot]; rw [he_symm]
      have hw2 : (W₂_tot : Fin d_out → Fin Htot → ℝ) j (e ⟨j, k⟩) = w₂ j k := by
        dsimp [W₂_tot]; rw [he_symm]; exact dite_eq_left rfl
      have hmul : (W₁_tot.mulVec x) (e ⟨j, k⟩) = ((W₁ j).mulVec x) k := by
        simp only [Matrix.mulVec, dotProduct, hrow]
      rw [hw2, hmul, hbias]
    · intro j' _ hjj; refine Finset.sum_eq_zero fun k _ ↦ ?_
      dsimp [W₂_tot]; rw [e.symm_apply_apply ⟨j', k⟩, dite_eq_right hjj, zero_mul]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [hreal]
  exact happrox j x hx

private noncomputable def trapWindow (lo hi t : ℝ) : ℝ :=
  min 1 (max 0 (min (t - (lo - 1)) ((hi + 1) - t)))

private lemma continuous_trapWindow (lo hi : ℝ) : Continuous (trapWindow lo hi) := by
  unfold trapWindow; fun_prop

private lemma trapWindow_eq_one {lo hi t : ℝ} (hlo : lo ≤ t) (hhi : t ≤ hi) :
    trapWindow lo hi t = 1 := by
  unfold trapWindow
  have hmin : 1 ≤ min (t - (lo - 1)) ((hi + 1) - t) := le_min (by linarith) (by linarith)
  rw [max_eq_right (zero_le_one.trans hmin), min_eq_left hmin]

private lemma trapWindow_eq_zero_of_le {lo hi t : ℝ} (ht : t ≤ lo - 1) :
    trapWindow lo hi t = 0 := by
  unfold trapWindow
  rw [max_eq_left ((min_le_left _ _).trans (by linarith)), min_eq_right zero_le_one]

private lemma trapWindow_eq_zero_of_ge {lo hi t : ℝ} (ht : hi + 1 ≤ t) :
    trapWindow lo hi t = 0 := by
  unfold trapWindow
  rw [max_eq_left ((min_le_right _ _).trans (by linarith)), min_eq_right zero_le_one]

private lemma sum_le_card_mul {α : Type*} (s : Finset α) (f : α → ℝ) (c : ℝ)
    (hf : ∀ x ∈ s, f x ≤ c) : ∑ x ∈ s, f x ≤ (s.card : ℝ) * c :=
  (Finset.sum_le_sum hf).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

private lemma card_top_edgeSet_le_sq {V : Type*} [Fintype V] [DecidableEq V]
    {B : ℕ} (hB : Fintype.card V ≤ B) :
    Fintype.card (⊤ : SimpleGraph V).edgeSet ≤ B * B :=
  (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans <|
    (Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := V))).trans <| by
      rw [Fintype.card_prod]; exact Nat.mul_le_mul hB hB

private lemma card_neighborFinset_lineGraph_le_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : ℕ} (hB : Fintype.card V ≤ B) (e : G.edgeSet) :
    (G.lineGraph.neighborFinset e).card ≤ B * B :=
  (Finset.card_le_univ _).trans
    ((Fintype.card_le_of_injective (completeLineEmbedding G)
      (completeLineEmbedding_injective G)).trans (card_top_edgeSet_le_sq hB))

private lemma card_neighborFinset_top_lineGraph_le_sq {V : Type*} [Fintype V] [DecidableEq V]
    {B : ℕ} (hB : Fintype.card V ≤ B) (e : (⊤ : SimpleGraph V).edgeSet) :
    ((⊤ : SimpleGraph V).lineGraph.neighborFinset e).card ≤ B * B :=
  (Finset.card_le_univ _).trans (card_top_edgeSet_le_sq hB)

private lemma exists_sigmoid_ann_phiMapVec_sep {N : ℕ}
    (χ : Set (Fin N → ℝ)) [Finite χ] :
    ∃ (η γ' : ℝ) (Φ_m : NeuralNetwork.ANN)
      (hm_in : Φ_m.inDim = N) (hm_out : Φ_m.outDim = N),
      0 < η ∧ 0 < γ' ∧
      ∀ p q : Sym2 χ, p ≠ q →
        ∃ j : Fin (2 * N), γ' ≤
          |phiMapVec (Φ_m.realizeAt Real.sigmoid hm_in hm_out) η (p.map Subtype.val) j -
           phiMapVec (Φ_m.realizeAt Real.sigmoid hm_in hm_out) η (q.map Subtype.val) j| := by
  suffices h : ∀ [Fintype χ], _ from @h (Fintype.ofFinite χ)
  intro _; classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨1, 1, NeuralNetwork.ANN.single ⟨0, 0⟩, rfl, rfl, zero_lt_one, zero_lt_one,
      fun p q hpq ↦ False.elim (hpq (Sym2.inductionOn₂ p q (fun a b c d ↦ ?_)))⟩
    rw [Subsingleton.elim a c, Subsingleton.elim b d]
  · obtain ⟨m₀, η, hη_pos, _, _, hinj₀⟩ := lem_injectivity χ
    let φ₀ : Sym2 χ → (Fin (2 * N) → ℝ) := fun p ↦ phiMapVec m₀ η (p.map Subtype.val)
    have hφ₀_inj : Function.Injective φ₀ := fun p q heq ↦
      Sym2.map.injective Subtype.val_injective <|
        hinj₀ (fun z hz ↦ let ⟨w, _, hw⟩ := Sym2.mem_map.mp hz; hw ▸ w.2)
          (fun z hz ↦ let ⟨w, _, hw⟩ := Sym2.mem_map.mp hz; hw ▸ w.2) heq
    let offDiag : Finset (Sym2 χ × Sym2 χ) := Finset.univ.filter (fun pq ↦ pq.1 ≠ pq.2)
    rcases offDiag.eq_empty_or_nonempty with hemp | hne
    · refine ⟨η, 1, NeuralNetwork.ANN.single ⟨0, 0⟩, rfl, rfl, hη_pos, zero_lt_one,
        fun p q hpq ↦ ?_⟩
      have hmem : (p, q) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ (p, q), hpq⟩
      rw [hemp] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
    · obtain ⟨pq₀, hpq₀_mem, hpq₀_min⟩ :=
        Finset.exists_min_image offDiag (fun pq ↦ ∑ j : Fin (2 * N), |φ₀ pq.1 j - φ₀ pq.2 j|) hne
      let γ : ℝ := ∑ j : Fin (2 * N), |φ₀ pq₀.1 j - φ₀ pq₀.2 j|
      have hγ_pos : 0 < γ := by
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp fun h ↦
          (Finset.mem_filter.mp hpq₀_mem).2 (hφ₀_inj h)
        exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hj₀))
          (Finset.single_le_sum (f := fun j : Fin (2 * N) ↦ |φ₀ pq₀.1 j - φ₀ pq₀.2 j|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀))
      have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      let τ : ℝ := γ / (16 * (N : ℝ) * η)
      have hτ_pos : 0 < τ := by positivity
      obtain ⟨Φ_m, hm_in, hm_out, _, hm_approx⟩ :=
        exists_singleHiddenLayerVec_sigmoid_approx_finite (Set.toFinite χ) m₀ hτ_pos
      let m_net := Φ_m.realizeAt Real.sigmoid hm_in hm_out
      let φ_net : Sym2 χ → (Fin (2 * N) → ℝ) := fun p ↦ phiMapVec m_net η (p.map Subtype.val)
      refine ⟨η, γ / (4 * (N : ℝ)), Φ_m, hm_in, hm_out, hη_pos, by positivity, fun p q hpq ↦ ?_⟩
      have hdist_γ : γ ≤ ∑ j : Fin (2 * N), |φ₀ p j - φ₀ q j| :=
        hpq₀_min (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_univ (p, q), hpq⟩)
      have hη_mul : 2 * η * τ = γ / (8 * (N : ℝ)) := by
        dsimp [τ]; field_simp [hη_pos.ne', hN_real.ne']; norm_num
      have hclose : ∀ (r : Sym2 χ) (j : Fin (2 * N)), |φ_net r j - φ₀ r j| < γ / (8 * (N : ℝ)) := by
        intro r j
        refine Sym2.inductionOn r (fun x y j ↦ ?_) j
        have hcoord : ∀ (u : χ) (i : Fin N),
            |(u.1 i + η * m_net u.1 i) - (u.1 i + η * m₀ u.1 i)| < η * τ := fun u i ↦ by
          have : (u.1 i + η * m_net u.1 i) - (u.1 i + η * m₀ u.1 i) =
              η * (m_net u.1 i - m₀ u.1 i) := by ring
          rw [this, abs_mul, abs_of_pos hη_pos]
          exact mul_lt_mul_of_pos_left (hm_approx u.1 u.2 i) hη_pos
        obtain ⟨s, hs⟩ := finSumFinEquiv.surjective (j.cast (Nat.two_mul N))
        rw [(by rw [hs, Fin.cast_cast, Fin.cast_eq_self] :
          j = (finSumFinEquiv s).cast (Nat.two_mul N).symm)]
        rcases s with i | i
        · change |phiMapVec m_net η s(x.1, y.1) ((Fin.castAdd N i).cast (Nat.two_mul N).symm) -
              phiMapVec m₀ η s(x.1, y.1) ((Fin.castAdd N i).cast (Nat.two_mul N).symm)| <
            γ / (8 * (N : ℝ))
          rw [phiMapVec_fst, phiMapVec_fst, phiMap_mk, phiMap_mk]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have htri := abs_add_le ((x.1 i + η * m_net x.1 i) - (x.1 i + η * m₀ x.1 i))
            ((y.1 i + η * m_net y.1 i) - (y.1 i + η * m₀ y.1 i))
          have hlin : ((x.1 i + η * m_net x.1 i) + (y.1 i + η * m_net y.1 i)) -
              ((x.1 i + η * m₀ x.1 i) + (y.1 i + η * m₀ y.1 i)) =
              ((x.1 i + η * m_net x.1 i) - (x.1 i + η * m₀ x.1 i)) +
              ((y.1 i + η * m_net y.1 i) - (y.1 i + η * m₀ y.1 i)) := by ring
          rw [hlin]; linarith [hcoord x i, hcoord y i]
        · change |phiMapVec m_net η s(x.1, y.1) ((Fin.natAdd N i).cast (Nat.two_mul N).symm) -
              phiMapVec m₀ η s(x.1, y.1) ((Fin.natAdd N i).cast (Nat.two_mul N).symm)| <
            γ / (8 * (N : ℝ))
          rw [phiMapVec_snd, phiMapVec_snd, phiMap_mk, phiMap_mk]; dsimp only
          have h1 := abs_abs_sub_abs_le_abs_sub
            ((x.1 i + η * m_net x.1 i) - (y.1 i + η * m_net y.1 i))
            ((x.1 i + η * m₀ x.1 i) - (y.1 i + η * m₀ y.1 i))
          have h2 := abs_sub ((x.1 i + η * m_net x.1 i) - (x.1 i + η * m₀ x.1 i))
            ((y.1 i + η * m_net y.1 i) - (y.1 i + η * m₀ y.1 i))
          have hlin : ((x.1 i + η * m_net x.1 i) - (y.1 i + η * m_net y.1 i)) -
              ((x.1 i + η * m₀ x.1 i) - (y.1 i + η * m₀ y.1 i)) =
              ((x.1 i + η * m_net x.1 i) - (x.1 i + η * m₀ x.1 i)) -
              ((y.1 i + η * m_net y.1 i) - (y.1 i + η * m₀ y.1 i)) := by ring
          rw [hlin] at h1; linarith [hcoord x i, hcoord y i]
      by_contra! hlt
      have hcoord_lt : ∀ j : Fin (2 * N), |φ₀ p j - φ₀ q j| < γ / (2 * (N : ℝ)) := fun j ↦ by
        have htri1 := abs_add_le (φ₀ p j - φ_net p j) (φ_net p j - φ₀ q j)
        have htri2 := abs_add_le (φ_net p j - φ_net q j) (φ_net q j - φ₀ q j)
        have heq1 : (φ₀ p j - φ_net p j) + (φ_net p j - φ₀ q j) = φ₀ p j - φ₀ q j := by ring
        have heq2 : (φ_net p j - φ_net q j) + (φ_net q j - φ₀ q j) = φ_net p j - φ₀ q j := by ring
        rw [heq1] at htri1; rw [heq2] at htri2
        have hpj : |φ₀ p j - φ_net p j| < γ / (8 * (N : ℝ)) := by
          rw [abs_sub_comm]; exact hclose p j
        have hqj := hclose q j
        have hltj := hlt j
        have hhalf : γ / (8 * (N : ℝ)) + γ / (4 * (N : ℝ)) + γ / (8 * (N : ℝ)) =
            γ / (2 * (N : ℝ)) := by field_simp [hN_real.ne']; norm_num
        linarith
      have hsum_lt : ∑ j : Fin (2 * N), |φ₀ p j - φ₀ q j| < γ := by
        have hne_fin : (Finset.univ : Finset (Fin (2 * N))).Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        calc ∑ j : Fin (2 * N), |φ₀ p j - φ₀ q j|
          _ < ∑ _j : Fin (2 * N), (γ / (2 * (N : ℝ))) :=
            Finset.sum_lt_sum_of_nonempty hne_fin fun j _ ↦ hcoord_lt j
          _ = (2 * (N : ℝ)) * (γ / (2 * (N : ℝ))) := by simp [Nat.cast_mul]
          _ = γ := by field_simp [hN_real.ne']
      linarith

private lemma exists_gin1_code_mlp {N B : ℕ}
    (χ : Set (Fin N → ℝ)) [Fintype χ]
    (m_net : (Fin N → ℝ) → (Fin N → ℝ)) {η γ' M_vec α : ℝ}
    (hγ'_pos : 0 < γ') (hM_nonneg : 0 ≤ M_vec) (hα_pos : 0 < α)
    (hφ_bound : ∀ (p : Sym2 χ) (j : Fin (2 * N)),
      |phiMapVec m_net η (p.map Subtype.val) j| ≤ M_vec)
    (hγ'_sep : ∀ p q : Sym2 χ, p ≠ q →
      ∃ j : Fin (2 * N), γ' ≤
        |phiMapVec m_net η (p.map Subtype.val) j -
         phiMapVec m_net η (q.map Subtype.val) j|) :
    ∃ (ε₁ : ℝ) (Φ₁ : NeuralNetwork.ANN) (code : Sym2 χ → ℝ),
      Φ₁.inDim = 2 * N ∧ Φ₁.outDim = 2 ∧ Φ₁.length = 2 ∧
      (∀ p, 1 ≤ code p) ∧
      (∀ p, code p ≤ (Fintype.card (Sym2 χ) : ℝ)) ∧
      (∀ p q, p ≠ q → 1 ≤ |code p - code q|) ∧
      ∀ (p : Sym2 χ) (y : Fin (2 * N) → ℝ)
        (h₁_in : Φ₁.inDim = 2 * N) (h₁_out : Φ₁.outDim = 2),
        (∀ j, (1 + ε₁) * phiMapVec m_net η (p.map Subtype.val) j - (B : ℝ) ^ 2 * M_vec ≤ y j ∧
          y j ≤ (1 + ε₁) * phiMapVec m_net η (p.map Subtype.val) j + (B : ℝ) ^ 2 * M_vec) →
        |Φ₁.realizeAt Real.sigmoid h₁_in h₁_out y 0 - code p| < α ∧
          Φ₁.realizeAt Real.sigmoid h₁_in h₁_out y 1 = 1 := by
  classical
  let φ_net : Sym2 χ → (Fin (2 * N) → ℝ) := fun p ↦ phiMapVec m_net η (p.map Subtype.val)
  let K : ℕ := Fintype.card (Sym2 χ)
  let equivK : Sym2 χ ≃ Fin K := Fintype.equivFin (Sym2 χ)
  let code : Sym2 χ → ℝ := fun p ↦ ((equivK p : ℕ) : ℝ) + 1
  have hcode_sep : ∀ p q : Sym2 χ, p ≠ q → 1 ≤ |code p - code q| := fun p q hpq ↦ by
    have hne : (equivK p : ℕ) ≠ (equivK q : ℕ) := fun h ↦ hpq (equivK.injective (Fin.ext h))
    rw [(by dsimp [code]; ring : code p - code q = ((equivK p : ℕ) : ℝ) - ((equivK q : ℕ) : ℝ))]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((equivK p : ℕ) : ℝ) + 1 ≤ ((equivK q : ℕ) : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : ((equivK q : ℕ) : ℝ) + 1 ≤ ((equivK p : ℕ) : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  let B₂ : ℝ := (B : ℝ) ^ 2
  have hB₂_nonneg : 0 ≤ B₂ := sq_nonneg _
  let ε₁ : ℝ := (2 * B₂ * M_vec + 2) / γ'
  have hε₁_pos : 0 < 1 + ε₁ := by have : 0 < ε₁ := div_pos (by positivity) hγ'_pos; linarith
  let lo₁ : Sym2 χ → (Fin (2 * N) → ℝ) := fun p j ↦ (1 + ε₁) * φ_net p j - B₂ * M_vec
  let hi₁ : Sym2 χ → (Fin (2 * N) → ℝ) := fun p j ↦ (1 + ε₁) * φ_net p j + B₂ * M_vec
  let ψ₁ : Sym2 χ → (Fin (2 * N) → ℝ) → ℝ :=
    fun p y ↦ ∏ j : Fin (2 * N), trapWindow (lo₁ p j) (hi₁ p j) (y j)
  have hψ₁_other : ∀ p q : Sym2 χ, p ≠ q → ∀ y : Fin (2 * N) → ℝ,
      (∀ j, lo₁ q j ≤ y j ∧ y j ≤ hi₁ q j) → ψ₁ p y = 0 := fun p q hpq y hy ↦ by
    obtain ⟨j, hj⟩ := hγ'_sep p q hpq
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    have hmul := mul_le_mul_of_nonneg_left hj hε₁_pos.le
    have hbig : 2 * B₂ * M_vec + 2 < (1 + ε₁) * γ' := by
      have : ε₁ * γ' = 2 * B₂ * M_vec + 2 := div_mul_cancel₀ _ hγ'_pos.ne'; nlinarith
    have hgap : 2 * B₂ * M_vec + 2 < |(1 + ε₁) * φ_net p j - (1 + ε₁) * φ_net q j| := by
      rw [← mul_sub, abs_mul, abs_of_pos hε₁_pos]; linarith
    rcases le_or_gt 0 ((1 + ε₁) * φ_net p j - (1 + ε₁) * φ_net q j) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hgap
      exact trapWindow_eq_zero_of_le (by dsimp [lo₁, hi₁] at *; linarith [(hy j).2])
    · rw [abs_of_neg hneg] at hgap
      exact trapWindow_eq_zero_of_ge (by dsimp [lo₁, hi₁] at *; linarith [(hy j).1])
  let R₁ : ℝ := (1 + ε₁) * M_vec + B₂ * M_vec
  let KE₁ : Set (EuclideanSpace ℝ (Fin (2 * N))) :=
    WithLp.toLp 2 '' (Set.univ.pi fun _ : Fin (2 * N) ↦ Set.Icc (-R₁) R₁)
  have hKE₁_comp : IsCompact KE₁ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  let f₁_0 : EuclideanSpace ℝ (Fin (2 * N)) → ℝ := fun y ↦ ∑ p : Sym2 χ, code p * ψ₁ p y.ofLp
  have hf₁_0_cont : Continuous f₁_0 := by
    unfold f₁_0
    exact continuous_finsetSum _ fun p _ ↦ continuous_const.mul <|
      continuous_finsetProd _ fun j _ ↦
        (continuous_trapWindow _ _).comp ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
  obtain ⟨H₁, W₁_1, b₁_1, w₂_1, b₂_1, happrox₁⟩ :=
    NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact hKE₁_comp hf₁_0_cont.continuousOn
      hα_pos
  let W₂_tot : Matrix (Fin 2) (Fin H₁) ℝ := Matrix.of fun r k ↦ if r = 0 then w₂_1 k else 0
  let b₂_tot : Fin 2 → ℝ := fun r ↦ if r = 0 then b₂_1 else 1
  let Φ₁ : NeuralNetwork.ANN := NeuralNetwork.ANN.mk (2 * N) 2
    (NeuralNetwork.ANNChain.cons ⟨W₁_1, b₁_1⟩ (NeuralNetwork.ANNChain.single ⟨W₂_tot, b₂_tot⟩))
  refine ⟨ε₁, Φ₁, code, rfl, rfl, rfl,
    fun p ↦ by dsimp [code]; linarith [Nat.cast_nonneg (α := ℝ) (equivK p : ℕ)],
    fun p ↦ by dsimp [code]; exact_mod_cast (equivK p).isLt, hcode_sep, fun p y _ _ hy ↦ ?_⟩
  have hy_in_K₁ : y ∈ Set.univ.pi fun _ : Fin (2 * N) ↦ Set.Icc (-R₁) R₁ := fun j _ ↦ by
    rw [Set.mem_Icc]; have h1 := hy j; have hφ := abs_le.mp (hφ_bound p j)
    dsimp [R₁, B₂] at h1 ⊢; exact ⟨by nlinarith [h1.1, hφ.1], by nlinarith [h1.2, hφ.2]⟩
  have hf₁_Y : f₁_0 (WithLp.toLp 2 y) = code p := by
    dsimp [f₁_0]; rw [Finset.sum_eq_single p]
    · dsimp only [ψ₁]
      rw [Finset.prod_eq_one fun j _ ↦ trapWindow_eq_one (hy j).1 (hy j).2, mul_one]
    · intro q _ hqp; rw [hψ₁_other q p hqp y hy, mul_zero]
    · intro hp; exact False.elim (hp (Finset.mem_univ p))
  refine ⟨?_, ?_⟩
  · have h0 : Φ₁.realizeAt Real.sigmoid rfl rfl y 0 =
        (NeuralNetwork.ANN.singleHiddenLayer W₁_1 b₁_1 w₂_1 b₂_1).realize Real.sigmoid y 0 := by
      rw [NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_singleHiddenLayer]
      change ∑ k : Fin H₁,
        (W₂_tot : Fin 2 → Fin H₁ → ℝ) 0 k * Real.sigmoid ((W₁_1.mulVec y) k + b₁_1 k) + b₂_tot 0 = _
      simp [W₂_tot, b₂_tot]
    have happ := happrox₁ (WithLp.toLp 2 y) ⟨y, hy_in_K₁, rfl⟩
    rw [hf₁_Y] at happ
    rw [h0]; exact happ
  · rw [NeuralNetwork.ANN.realizeAt_rfl]
    change ∑ k : Fin H₁,
      (W₂_tot : Fin 2 → Fin H₁ → ℝ) 1 k * Real.sigmoid ((W₁_1.mulVec y) k + b₁_1 k) + b₂_tot 1 = 1
    simp [W₂_tot, b₂_tot]

private lemma exists_gin2_filtration_mlp {N B : ℕ}
    (χ : Set (Fin N → ℝ)) [Fintype χ] (code : Sym2 χ → ℝ)
    (hcode_ge : ∀ p, 1 ≤ code p) (hcode_le : ∀ p, code p ≤ (Fintype.card (Sym2 χ) : ℝ))
    (hcode_sep : ∀ p q, p ≠ q → 1 ≤ |code p - code q|) :
    ∃ (ε₂ ρ : ℝ) (Φ₂ : NeuralNetwork.ANN) (ef : Sym2 χ → ℝ),
      Φ₂.inDim = 2 ∧ Φ₂.outDim = 1 ∧ Φ₂.length = 2 ∧
      1 + ε₂ = 4 * ((B : ℝ) ^ 2 + 1) * ((Fintype.card (Sym2 χ) : ℝ) + 2) ∧
      0 < 1 + ε₂ ∧ 8 * (B : ℝ) ^ 2 + 8 ≤ 1 + ε₂ ∧
      0 < ρ ∧ ρ ≤ 1 / 16 ∧
      (∀ p, 0 < ef p - ρ) ∧ (∀ p, ef p + ρ < 1 / 2) ∧
      (∀ p q, p ≠ q → 2 * ρ < |ef p - ef q|) ∧
      (∀ (p : Sym2 χ) (z : Fin 2 → ℝ) (h₂_in : Φ₂.inDim = 2) (h₂_out : Φ₂.outDim = 1),
        (1 + ε₂) * code p - 1 / 4 ≤ z 0 →
        z 0 ≤ (1 + ε₂) * code p + (B : ℝ) ^ 2 * ((Fintype.card (Sym2 χ) : ℝ) + 1) + 1 / 4 →
        (B : ℝ) ^ 2 + 7 / 4 ≤ z 1 →
        z 1 ≤ (1 + ε₂) * (9 / 8) + (B : ℝ) ^ 2 * (9 / 8) →
        |Φ₂.realizeAt Real.sigmoid h₂_in h₂_out z 0 - ef p| < ρ) ∧
      (∀ (z : Fin 2 → ℝ) (h₂_in : Φ₂.inDim = 2) (h₂_out : Φ₂.outDim = 1),
        0 ≤ z 0 → z 0 ≤ (B : ℝ) ^ 2 * ((Fintype.card (Sym2 χ) : ℝ) + 1) →
        0 ≤ z 1 → z 1 ≤ (B : ℝ) ^ 2 →
        |Φ₂.realizeAt Real.sigmoid h₂_in h₂_out z 0 - 7 / 8| < ρ) := by
  classical
  let K : ℕ := Fintype.card (Sym2 χ)
  let B₂ : ℝ := (B : ℝ) ^ 2
  have hB₂_nonneg : 0 ≤ B₂ := sq_nonneg _
  have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  let ε₂ : ℝ := 4 * (B₂ + 1) * ((K : ℝ) + 2) - 1
  have h1ε₂ : 1 + ε₂ = 4 * (B₂ + 1) * ((K : ℝ) + 2) := by ring
  have h1ε₂_pos : 0 < 1 + ε₂ := by rw [h1ε₂]; positivity
  let ef : Sym2 χ → ℝ := fun p ↦ code p / (3 * ((K : ℝ) + 1))
  let ρ : ℝ := 1 / (8 * ((K : ℝ) + 2))
  have hρ_pos : 0 < ρ := by positivity
  have h2ρ_lt : 2 * ρ < 1 / (3 * ((K : ℝ) + 1)) := by
    have : 2 * ρ = 1 / (4 * ((K : ℝ) + 2)) := by dsimp [ρ]; field_simp; norm_num
    rw [this, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  let lo₂ : Sym2 χ → ℝ := fun p ↦ (1 + ε₂) * code p - 1 / 4
  let hi₂ : Sym2 χ → ℝ := fun p ↦ (1 + ε₂) * code p + B₂ * ((K : ℝ) + 1) + 1 / 4
  let R₂_0 : ℝ := (1 + ε₂) * ((K : ℝ) + 1) + B₂ * ((K : ℝ) + 1) + 1 / 4
  let R₂_1 : ℝ := (1 + ε₂) * (9 / 8) + B₂ * (9 / 8)
  let K₂ : Set (Fin 2 → ℝ) :=
    Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Set.Icc 0 R₂_0 else Set.Icc 0 R₂_1
  let KE₂ : Set (EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 '' K₂
  have hKE₂_comp : IsCompact KE₂ :=
    (isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc).image
      (PiLp.continuous_toLp 2 _)
  let σ_act : ℝ → ℝ := fun t ↦ min 1 (max 0 (t - (B₂ + 1 / 2)))
  have hσ_cont : Continuous σ_act := by unfold σ_act; fun_prop
  let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    (1 - σ_act (z.ofLp 1)) * (7 / 8) +
      σ_act (z.ofLp 1) * ∑ p : Sym2 χ, ef p * trapWindow (lo₂ p) (hi₂ p) (z.ofLp 0)
  have hf₂_cont : Continuous f₂ := by
    unfold f₂
    have hz0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    have hz1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
    exact (((continuous_const.sub (hσ_cont.comp hz1)).mul continuous_const).add <|
      (hσ_cont.comp hz1).mul <| continuous_finsetSum _ fun p _ ↦
        continuous_const.mul ((continuous_trapWindow _ _).comp hz0))
  obtain ⟨H₂, W₁_2, b₁_2, w₂_2, b₂_2, happrox₂⟩ :=
    NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact hKE₂_comp
      hf₂_cont.continuousOn hρ_pos
  refine ⟨ε₂, ρ, NeuralNetwork.ANN.singleHiddenLayer W₁_2 b₁_2 w₂_2 b₂_2, ef, rfl, rfl, rfl,
    h1ε₂, h1ε₂_pos, by change 8 * B₂ + 8 ≤ 1 + ε₂; rw [h1ε₂]; nlinarith, hρ_pos,
    by dsimp [ρ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith,
    fun p ↦ by
      have := div_le_div_of_nonneg_right (hcode_ge p) (by positivity : (0 : ℝ) ≤ 3 * ((K : ℝ) + 1))
      linarith,
    fun p ↦ by
      have h1 : ef p ≤ (K : ℝ) / (3 * ((K : ℝ) + 1)) :=
        div_le_div_of_nonneg_right (hcode_le p) (by positivity)
      have h2 : (K : ℝ) / (3 * ((K : ℝ) + 1)) < 1 / 3 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      have hρ_le_8 : ρ ≤ 1 / 16 := by
        dsimp [ρ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith,
    fun p q hpq ↦ by
      have hden : (0 : ℝ) < 3 * ((K : ℝ) + 1) := by positivity
      have h1 : 1 / (3 * ((K : ℝ) + 1)) ≤ |ef p - ef q| := by
        rw [(by dsimp [ef]; ring : ef p - ef q = (code p - code q) / (3 * ((K : ℝ) + 1))),
          abs_div, abs_of_pos hden]
        exact div_le_div_of_nonneg_right (hcode_sep p q hpq) hden.le
      linarith [h2ρ_lt], ?_, ?_⟩
  · intro p z _ _ hz0_lo hz0_hi hz1_lo hz1_hi
    have hz_in_K₂ : z ∈ K₂ := fun i _ ↦ by
      fin_cases i
      · have hlo0 : 0 ≤ lo₂ p := by
          dsimp [lo₂]; have := hcode_ge p
          have : 8 ≤ 1 + ε₂ := by rw [h1ε₂]; nlinarith
          nlinarith
        refine ⟨hlo0.trans hz0_lo, hz0_hi.trans ?_⟩
        dsimp [hi₂, R₂_0]; nlinarith [h1ε₂_pos, hcode_le p]
      · refine ⟨?_, hz1_hi⟩; change 0 ≤ z 1; change B₂ + 7 / 4 ≤ z 1 at hz1_lo; linarith
    have hf₂_Z : f₂ (WithLp.toLp 2 z) = ef p := by
      have hσ1 : σ_act (z 1) = 1 := by
        unfold σ_act; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      dsimp [f₂]; rw [hσ1, sub_self, zero_mul, zero_add, one_mul, Finset.sum_eq_single p]
      · rw [trapWindow_eq_one hz0_lo hz0_hi, mul_one]
      · intro q _ hqp
        have h1ε₂_big : B₂ * ((K : ℝ) + 1) + 5 / 2 < (1 + ε₂) * |code q - code p| := by
          have := le_mul_of_one_le_right h1ε₂_pos.le (hcode_sep q p hqp)
          have : B₂ * ((K : ℝ) + 1) + 5 / 2 < 1 + ε₂ := by rw [h1ε₂]; nlinarith
          linarith
        rcases le_or_gt 0 (code q - code p) with hpos | hneg
        · rw [abs_of_nonneg hpos] at h1ε₂_big
          rw [trapWindow_eq_zero_of_le (by
            dsimp [lo₂, hi₂] at *; have := mul_sub (1 + ε₂) (code q) (code p); linarith), mul_zero]
        · rw [abs_of_neg hneg] at h1ε₂_big
          rw [trapWindow_eq_zero_of_ge (by
            dsimp [lo₂, hi₂] at *
            have : (1 + ε₂) * -(code q - code p) = (1 + ε₂) * code p - (1 + ε₂) * code q := by ring
            linarith), mul_zero]
      · intro hp; exact False.elim (hp (Finset.mem_univ p))
    have happ := happrox₂ (WithLp.toLp 2 z) ⟨z, hz_in_K₂, rfl⟩
    rwa [hf₂_Z] at happ
  · intro z _ _ hz0_lo hz0_hi hz1_lo hz1_hi
    have hz_in_K₂ : z ∈ K₂ := fun i _ ↦ by
      fin_cases i
      · refine ⟨hz0_lo, hz0_hi.trans ?_⟩; dsimp [R₂_0, K, B₂]; nlinarith [h1ε₂_pos, hK_nonneg]
      · refine ⟨hz1_lo, hz1_hi.trans ?_⟩; dsimp [R₂_1, B₂]; nlinarith [h1ε₂_pos]
    have hf₂_Z : f₂ (WithLp.toLp 2 z) = 7 / 8 := by
      have hσ0 : σ_act (z 1) = 0 := by
        unfold σ_act; rw [max_eq_left (by linarith), min_eq_right zero_le_one]
      dsimp [f₂]; rw [hσ0, sub_zero, one_mul, zero_mul, add_zero]
    have happ := happrox₂ (WithLp.toLp 2 z) ⟨z, hz_in_K₂, rfl⟩
    rwa [hf₂_Z] at happ

private lemma lgvrEdgeFiltration_bounds_of_approx.{u} {N B : ℕ}
    {χ : Set (Fin N → ℝ)} [Fintype χ]
    {m_net : (Fin N → ℝ) → (Fin N → ℝ)} {η ε₁ ε₂ M_vec α ρ : ℝ}
    {Φ₁ Φ₂ : NeuralNetwork.ANN}
    (h₁_in : Φ₁.inDim = 2 * N) (h₁_out : Φ₁.outDim = 2)
    (h₂_in : Φ₂.inDim = 2) (h₂_out : Φ₂.outDim = 1)
    {code ef : Sym2 χ → ℝ}
    (hM_nonneg : 0 ≤ M_vec)
    (hφ_bound : ∀ (p : Sym2 χ) (j : Fin (2 * N)),
      |phiMapVec m_net η (p.map Subtype.val) j| ≤ M_vec)
    (hcode_ge : ∀ p, 1 ≤ code p) (hcode_le : ∀ p, code p ≤ (Fintype.card (Sym2 χ) : ℝ))
    (hα_le : α ≤ 1 / 32) (h1ε₂_pos : 0 < 1 + ε₂)
    (h1ε₂_ge : 8 * (B : ℝ) ^ 2 + 8 ≤ 1 + ε₂) (h1ε₂_α : (1 + ε₂) * α = 1 / 4)
    (hρ_le : ρ ≤ 1 / 16)
    (hmlp₁ : ∀ (p : Sym2 χ) (y : Fin (2 * N) → ℝ)
      (h₁_in : Φ₁.inDim = 2 * N) (h₁_out : Φ₁.outDim = 2),
      (∀ j, (1 + ε₁) * phiMapVec m_net η (p.map Subtype.val) j - (B : ℝ) ^ 2 * M_vec ≤ y j ∧
        y j ≤ (1 + ε₁) * phiMapVec m_net η (p.map Subtype.val) j + (B : ℝ) ^ 2 * M_vec) →
      |Φ₁.realizeAt Real.sigmoid h₁_in h₁_out y 0 - code p| < α ∧
        Φ₁.realizeAt Real.sigmoid h₁_in h₁_out y 1 = 1)
    (hmlp₂_act : ∀ (p : Sym2 χ) (z : Fin 2 → ℝ) (h₂_in : Φ₂.inDim = 2) (h₂_out : Φ₂.outDim = 1),
      (1 + ε₂) * code p - 1 / 4 ≤ z 0 →
      z 0 ≤ (1 + ε₂) * code p + (B : ℝ) ^ 2 * ((Fintype.card (Sym2 χ) : ℝ) + 1) + 1 / 4 →
      (B : ℝ) ^ 2 + 7 / 4 ≤ z 1 → z 1 ≤ (1 + ε₂) * (9 / 8) + (B : ℝ) ^ 2 * (9 / 8) →
      |Φ₂.realizeAt Real.sigmoid h₂_in h₂_out z 0 - ef p| < ρ)
    (hmlp₂_virt : ∀ (z : Fin 2 → ℝ) (h₂_in : Φ₂.inDim = 2) (h₂_out : Φ₂.outDim = 1),
      0 ≤ z 0 → z 0 ≤ (B : ℝ) ^ 2 * ((Fintype.card (Sym2 χ) : ℝ) + 1) →
      0 ≤ z 1 → z 1 ≤ (B : ℝ) ^ 2 → |Φ₂.realizeAt Real.sigmoid h₂_in h₂_out z 0 - 7 / 8| < ρ)
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : V → (Fin N → ℝ))
    (hcard : Fintype.card V ≤ B) (hC : ∀ v, C v ∈ χ) :
    (∀ e : G.edgeSet,
      lgvrEdgeFiltration G C m_net η ε₁ (Φ₁.realizeAt Real.sigmoid h₁_in h₁_out)
        ε₂ (Φ₂.realizeAt Real.sigmoid h₂_in h₂_out) (completeLineEmbedding G e) ∈
        Set.Ioo (ef (coloredEdgeSub G C hC e) - ρ) (ef (coloredEdgeSub G C hC e) + ρ)) ∧
    (∀ e : (⊤ : SimpleGraph V).edgeSet,
      e ∉ Set.range (completeLineEmbedding G) →
      1 / 2 < lgvrEdgeFiltration G C m_net η ε₁ (Φ₁.realizeAt Real.sigmoid h₁_in h₁_out)
        ε₂ (Φ₂.realizeAt Real.sigmoid h₂_in h₂_out) e ∧
      lgvrEdgeFiltration G C m_net η ε₁ (Φ₁.realizeAt Real.sigmoid h₁_in h₁_out)
        ε₂ (Φ₂.realizeAt Real.sigmoid h₂_in h₂_out) e < 1) := by
  let B₂ : ℝ := (B : ℝ) ^ 2; let K : ℕ := Fintype.card (Sym2 χ)
  have hdeg_G : ∀ e : G.edgeSet, ((G.lineGraph.neighborFinset e).card : ℝ) ≤ B₂ := fun e ↦ by
    simpa [B₂, sq] using (Nat.cast_le (α := ℝ)).mpr (card_neighborFinset_lineGraph_le_sq G hcard e)
  have hdeg_top : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      (((⊤ : SimpleGraph V).lineGraph.neighborFinset e).card : ℝ) ≤ B₂ := fun e ↦ by
    simpa [B₂, sq] using
      (Nat.cast_le (α := ℝ)).mpr (card_neighborFinset_top_lineGraph_le_sq hcard e)
  let X_tphi := tPhiVec G C m_net η
  let X₁ := ginNodeLayer G.lineGraph ε₁ (Φ₁.realizeAt Real.sigmoid h₁_in h₁_out) X_tphi
  have hX₁_bounds : ∀ e₀ : G.edgeSet,
      |X₁ e₀ 0 - code (coloredEdgeSub G C hC e₀)| < α ∧ X₁ e₀ 1 = 1 := fun e₀ ↦ by
    let p₀ := coloredEdgeSub G C hC e₀
    let Y := (1 + ε₁) • X_tphi e₀ + ∑ e' ∈ G.lineGraph.neighborFinset e₀, X_tphi e'
    have hXtphi_val : ∀ e' : G.edgeSet,
        X_tphi e' = phiMapVec m_net η ((coloredEdgeSub G C hC e').map Subtype.val) :=
      fun e' ↦ congrArg (phiMapVec m_net η) (map_subtype_coloredEdgeSub G C hC e').symm
    refine hmlp₁ p₀ Y h₁_in h₁_out fun j ↦ ?_
    have hnbr := abs_le.mp <| (Finset.abs_sum_le_sum_abs _ _).trans <|
      (sum_le_card_mul (G.lineGraph.neighborFinset e₀) (fun e' ↦ |X_tphi e' j|) M_vec
        fun e' _ ↦ by rw [hXtphi_val e']; exact hφ_bound _ j).trans
        (mul_le_mul_of_nonneg_right (hdeg_G e₀) hM_nonneg)
    have hY_j : Y j = (1 + ε₁) * phiMapVec m_net η (p₀.map Subtype.val) j +
        ∑ e' ∈ G.lineGraph.neighborFinset e₀, X_tphi e' j := by
      simp only [Y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hXtphi_val e₀, p₀]
    rw [hY_j]; change (1 + ε₁) * phiMapVec m_net η (p₀.map Subtype.val) j - B₂ * M_vec ≤ _ ∧
      _ ≤ (1 + ε₁) * phiMapVec m_net η (p₀.map Subtype.val) j + B₂ * M_vec
    exact ⟨by linarith [hnbr.1], by linarith [hnbr.2]⟩
  let X₀ := zeroPadLineColor G X₁
  have hX₀_bounds : ∀ e' : (⊤ : SimpleGraph V).edgeSet,
      (0 ≤ X₀ e' 0 ∧ X₀ e' 0 ≤ (K : ℝ) + 1) ∧ (0 ≤ X₀ e' 1 ∧ X₀ e' 1 ≤ 1) := fun e' ↦ by
    dsimp only [X₀]
    by_cases he' : e'.1 ∈ G.edgeSet
    · have hact : e' = completeLineEmbedding G ⟨e'.1, he'⟩ :=
        Subtype.ext (coe_completeLineEmbedding G ⟨e'.1, he'⟩).symm
      have hpad : zeroPadLineColor G X₁ e' = X₁ ⟨e'.1, he'⟩ := by
        conv_lhs => rw [hact]; exact zeroPadLineColor_completeLineEmbedding G X₁ ⟨e'.1, he'⟩
      rw [hpad, (hX₁_bounds ⟨e'.1, he'⟩).2]
      have hb := abs_lt.mp (hX₁_bounds ⟨e'.1, he'⟩).1
      exact ⟨⟨by linarith [hcode_ge (coloredEdgeSub G C hC ⟨e'.1, he'⟩)],
        by linarith [hcode_le (coloredEdgeSub G C hC ⟨e'.1, he'⟩)]⟩, zero_le_one, le_rfl⟩
    · rw [zeroPadLineColor_of_notMem G X₁ he']; simp only [Pi.zero_apply]
      exact ⟨⟨le_rfl, by positivity⟩, le_rfl, zero_le_one⟩
  have hsum0 : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      0 ≤ ∑ e' ∈ (⊤ : SimpleGraph V).lineGraph.neighborFinset e, X₀ e' 0 ∧
      ∑ e' ∈ (⊤ : SimpleGraph V).lineGraph.neighborFinset e, X₀ e' 0 ≤ B₂ * ((K : ℝ) + 1) :=
    fun e ↦ ⟨Finset.sum_nonneg fun e' _ ↦ (hX₀_bounds e').1.1,
      (sum_le_card_mul _ _ ((K : ℝ) + 1) fun e' _ ↦ (hX₀_bounds e').1.2).trans
        (mul_le_mul_of_nonneg_right (hdeg_top e) (by positivity))⟩
  have hsum1 : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      0 ≤ ∑ e' ∈ (⊤ : SimpleGraph V).lineGraph.neighborFinset e, X₀ e' 1 ∧
      ∑ e' ∈ (⊤ : SimpleGraph V).lineGraph.neighborFinset e, X₀ e' 1 ≤ B₂ :=
    fun e ↦ ⟨Finset.sum_nonneg fun e' _ ↦ (hX₀_bounds e').2.1,
      (sum_le_card_mul _ _ 1 fun e' _ ↦ (hX₀_bounds e').2.2).trans (by simpa using hdeg_top e)⟩
  refine ⟨fun e₀ ↦ ?_, fun e he ↦ ?_⟩
  · let e := completeLineEmbedding G e₀; let p₀ := coloredEdgeSub G C hC e₀
    let Z := (1 + ε₂) • X₀ e + ∑ e' ∈ (⊤ : SimpleGraph V).lineGraph.neighborFinset e, X₀ e'
    have hX₀_e : X₀ e = X₁ e₀ := zeroPadLineColor_completeLineEmbedding G X₁ e₀
    have hZ0 : Z 0 = (1 + ε₂) * X₁ e₀ 0 +
        ∑ e' ∈ (⊤ : SimpleGraph V).lineGraph.neighborFinset e, X₀ e' 0 := by
      simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hX₀_e, Finset.sum_apply]
    have hZ1 : Z 1 = (1 + ε₂) +
        ∑ e' ∈ (⊤ : SimpleGraph V).lineGraph.neighborFinset e, X₀ e' 1 := by
      simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hX₀_e, (hX₁_bounds e₀).2,
        mul_one, Finset.sum_apply]
    have hX₁0_err := abs_lt.mp (hX₁_bounds e₀).1
    have hmul_lo := mul_lt_mul_of_pos_left
      (by linarith [hX₁0_err.1] : code p₀ - α < X₁ e₀ 0) h1ε₂_pos
    have hmul_hi := mul_lt_mul_of_pos_left
      (by linarith [hX₁0_err.2] : X₁ e₀ 0 < code p₀ + α) h1ε₂_pos
    rw [mul_sub, h1ε₂_α] at hmul_lo; rw [mul_add, h1ε₂_α] at hmul_hi
    have herr := abs_lt.mp (hmlp₂_act p₀ Z h₂_in h₂_out (by linarith [(hsum0 e).1])
      (by change Z 0 ≤ (1 + ε₂) * code p₀ + B₂ * ((K : ℝ) + 1) + 1 / 4; linarith [(hsum0 e).2])
      (by have : 8 * B₂ + 8 ≤ 1 + ε₂ := h1ε₂_ge; change B₂ + 7 / 4 ≤ Z 1
          linarith [(hsum1 e).1, sq_nonneg (B : ℝ)])
      (by change Z 1 ≤ (1 + ε₂) * (9 / 8) + B₂ * (9 / 8); nlinarith [(hsum1 e).2, h1ε₂_pos]))
    change ef p₀ - ρ < Φ₂.realizeAt Real.sigmoid h₂_in h₂_out Z 0 ∧
      Φ₂.realizeAt Real.sigmoid h₂_in h₂_out Z 0 < ef p₀ + ρ
    exact ⟨by linarith, by linarith⟩
  · let Z := (1 + ε₂) • X₀ e + ∑ e' ∈ (⊤ : SimpleGraph V).lineGraph.neighborFinset e, X₀ e'
    have hX₀_e : X₀ e = 0 := zeroPadLineColor_of_not_mem_range G X₁ he
    have hZ0 : Z 0 = ∑ e' ∈ (⊤ : SimpleGraph V).lineGraph.neighborFinset e, X₀ e' 0 := by
      simp only [Z, hX₀_e, smul_zero, zero_add, Finset.sum_apply]
    have hZ1 : Z 1 = ∑ e' ∈ (⊤ : SimpleGraph V).lineGraph.neighborFinset e, X₀ e' 1 := by
      simp only [Z, hX₀_e, smul_zero, zero_add, Finset.sum_apply]
    have herr := abs_lt.mp (hmlp₂_virt Z h₂_in h₂_out
      (by rw [hZ0]; exact (hsum0 e).1)
      (by change Z 0 ≤ B₂ * ((K : ℝ) + 1); rw [hZ0]; exact (hsum0 e).2)
      (by rw [hZ1]; exact (hsum1 e).1)
      (by change Z 1 ≤ B₂; rw [hZ1]; exact (hsum1 e).2))
    change 1 / 2 < Φ₂.realizeAt Real.sigmoid h₂_in h₂_out Z 0 ∧
      Φ₂.realizeAt Real.sigmoid h₂_in h₂_out Z 0 < 1
    exact ⟨by linarith, by linarith⟩

/-- **Bounded-Size Genuine `Real.sigmoid` `ANN` + 1-Layer GIN Realization of Algorithm 1**:
for any feature dimension `N : ℕ`, finite feature set `χ : Set (Fin N → ℝ)`, and vertex-size
bound `B : ℕ`, there exist genuine `Real.sigmoid`-activated `NeuralNetwork.ANN` networks `Φ_m`,
`Φ₁`, `Φ₂` (with single-hidden-layer GIN MLPs `Φ₁` and `Φ₂` of depth `2`) and scalars
`η, ε₁, ε₂` such that for all graphs `G` of order `≤ B` with vertex colors in `χ`:
1. `0 < c_tilde (completeLineEmbedding G e) < 1 / 2` on every actual edge `e : G.edgeSet`,
2. `c_tilde` on actual edges uniquely determines `coloredEdge G C e` across all such graphs, and
3. `1 / 2 < c_tilde e` (and `c_tilde e < 1`) on every virtual edge
   `e ∉ Set.range (completeLineEmbedding G)`. -/
theorem exists_algo1_sigmoid_ann_finite.{u, v} {N : ℕ}
    (χ : Set (Fin N → ℝ)) (hχ : χ.Finite) (B : ℕ) :
    ∃ (d₁ : ℕ) (η ε₁ ε₂ : ℝ) (Φ_m Φ₁ Φ₂ : NeuralNetwork.ANN)
      (hm_in : Φ_m.inDim = N) (hm_out : Φ_m.outDim = N)
      (h₁_in : Φ₁.inDim = 2 * N) (h₁_out : Φ₁.outDim = d₁)
      (h₂_in : Φ₂.inDim = d₁) (h₂_out : Φ₂.outDim = 1),
      0 < η ∧ Φ₁.length = 2 ∧ Φ₂.length = 2 ∧
      (∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (C : V → (Fin N → ℝ)),
        Fintype.card V ≤ B → (∀ v, C v ∈ χ) →
        let c_tilde := lgvrEdgeFiltration G C
          (Φ_m.realizeAt Real.sigmoid hm_in hm_out) η
          ε₁ (Φ₁.realizeAt Real.sigmoid h₁_in h₁_out)
          ε₂ (Φ₂.realizeAt Real.sigmoid h₂_in h₂_out)
        (∀ e : G.edgeSet,
          0 < c_tilde (completeLineEmbedding G e) ∧
          c_tilde (completeLineEmbedding G e) < 1 / 2) ∧
        (∀ e : (⊤ : SimpleGraph V).edgeSet,
          e ∉ Set.range (completeLineEmbedding G) →
          1 / 2 < c_tilde e ∧ c_tilde e < 1)) ∧
      (∀ {V₁ : Type u} [Fintype V₁] [DecidableEq V₁]
        (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (C₁ : V₁ → (Fin N → ℝ))
        {V₂ : Type v} [Fintype V₂] [DecidableEq V₂]
        (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (C₂ : V₂ → (Fin N → ℝ)),
        Fintype.card V₁ ≤ B → Fintype.card V₂ ≤ B →
        (∀ v, C₁ v ∈ χ) → (∀ v, C₂ v ∈ χ) →
        ∀ (e₁ : G₁.edgeSet) (e₂ : G₂.edgeSet),
          lgvrEdgeFiltration G₁ C₁
            (Φ_m.realizeAt Real.sigmoid hm_in hm_out) η
            ε₁ (Φ₁.realizeAt Real.sigmoid h₁_in h₁_out)
            ε₂ (Φ₂.realizeAt Real.sigmoid h₂_in h₂_out)
            (completeLineEmbedding G₁ e₁) =
          lgvrEdgeFiltration G₂ C₂
            (Φ_m.realizeAt Real.sigmoid hm_in hm_out) η
            ε₁ (Φ₁.realizeAt Real.sigmoid h₁_in h₁_out)
            ε₂ (Φ₂.realizeAt Real.sigmoid h₂_in h₂_out)
            (completeLineEmbedding G₂ e₂) →
          coloredEdge G₁ C₁ e₁ = coloredEdge G₂ C₂ e₂) := by
  suffices h : ∀ [Fintype χ], _ from @h hχ.fintype
  intro _; classical
  have : Finite χ := hχ.to_subtype
  obtain ⟨η, γ', Φ_m, hm_in, hm_out, hη_pos, hγ'_pos, hγ'_sep⟩ :=
    exists_sigmoid_ann_phiMapVec_sep χ
  let K : ℕ := Fintype.card (Sym2 χ)
  let M_vec : ℝ := ∑ pq : Sym2 χ × Fin (2 * N),
    |phiMapVec (Φ_m.realizeAt Real.sigmoid hm_in hm_out) η (pq.1.map Subtype.val) pq.2|
  have hM_nonneg : 0 ≤ M_vec := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hφ_bound : ∀ (p : Sym2 χ) (j : Fin (2 * N)),
      |phiMapVec (Φ_m.realizeAt Real.sigmoid hm_in hm_out) η (p.map Subtype.val) j| ≤ M_vec :=
    fun p j ↦ Finset.single_le_sum (f := fun pq : Sym2 χ × Fin (2 * N) ↦
      |phiMapVec (Φ_m.realizeAt Real.sigmoid hm_in hm_out) η (pq.1.map Subtype.val) pq.2|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (p, j))
  let α : ℝ := 1 / (16 * ((B : ℝ) ^ 2 + 1) * ((K : ℝ) + 2))
  have hα_le : α ≤ 1 / 32 := by
    dsimp [α]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (B : ℝ), Nat.cast_nonneg (α := ℝ) K]
  obtain ⟨ε₁, Φ₁, code, h₁_in, h₁_out, h₁_len, hcode_ge, hcode_le, hcode_sep, hmlp₁⟩ :=
    exists_gin1_code_mlp χ (Φ_m.realizeAt Real.sigmoid hm_in hm_out) (B := B) (α := α)
      hγ'_pos hM_nonneg (by positivity) hφ_bound hγ'_sep
  obtain ⟨ε₂, ρ, Φ₂, ef, h₂_in, h₂_out, h₂_len, h1ε₂_eq, h1ε₂_pos, h1ε₂_ge, _, hρ_le,
    hef_lo, hef_hi, hef_sep, hmlp₂_act, hmlp₂_virt⟩ :=
    exists_gin2_filtration_mlp χ code (B := B) hcode_ge hcode_le hcode_sep
  have h1ε₂_α : (1 + ε₂) * α = 1 / 4 := by
    rw [h1ε₂_eq]; dsimp [α, K]
    have hne : ((B : ℝ) ^ 2 + 1) * ((Fintype.card (Sym2 χ) : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hne]; norm_num
  refine ⟨2, η, ε₁, ε₂, Φ_m, Φ₁, Φ₂, hm_in, hm_out, h₁_in, h₁_out, h₂_in, h₂_out,
    hη_pos, h₁_len, h₂_len,
    fun {V} _ _ G _ C hcard hC ↦
      have ⟨hact, hvirt⟩ := lgvrEdgeFiltration_bounds_of_approx.{u} h₁_in h₁_out h₂_in h₂_out
        hM_nonneg hφ_bound hcode_ge hcode_le hα_le h1ε₂_pos h1ε₂_ge h1ε₂_α hρ_le
        hmlp₁ hmlp₂_act hmlp₂_virt G C hcard hC
      ⟨fun e ↦ ⟨(hef_lo _).trans (hact e).1, (hact e).2.trans (hef_hi _)⟩, hvirt⟩,
    fun {V₁} _ _ G₁ _ C₁ {V₂} _ _ G₂ _ C₂ hcard₁ hcard₂ hC₁ hC₂ e₁ e₂ heq ↦ ?_⟩
  have hb₁ := (lgvrEdgeFiltration_bounds_of_approx.{u} h₁_in h₁_out h₂_in h₂_out
    hM_nonneg hφ_bound hcode_ge hcode_le hα_le h1ε₂_pos h1ε₂_ge h1ε₂_α hρ_le
    hmlp₁ hmlp₂_act hmlp₂_virt G₁ C₁ hcard₁ hC₁).1 e₁
  have hb₂ := (lgvrEdgeFiltration_bounds_of_approx.{v} h₁_in h₁_out h₂_in h₂_out
    hM_nonneg hφ_bound hcode_ge hcode_le hα_le h1ε₂_pos h1ε₂_ge h1ε₂_α hρ_le
    hmlp₁ hmlp₂_act hmlp₂_virt G₂ C₂ hcard₂ hC₂).1 e₂
  rw [heq] at hb₁
  rw [Set.mem_Ioo] at hb₁ hb₂
  have hsub : coloredEdgeSub G₁ C₁ hC₁ e₁ = coloredEdgeSub G₂ C₂ hC₂ e₂ := by
    by_contra hne
    have hlt : |ef (coloredEdgeSub G₁ C₁ hC₁ e₁) - ef (coloredEdgeSub G₂ C₂ hC₂ e₂)| < 2 * ρ :=
      abs_lt.mpr ⟨by linarith [hb₁.1, hb₂.2], by linarith [hb₁.2, hb₂.1]⟩
    linarith [hef_sep _ _ hne]
  rw [← map_subtype_coloredEdgeSub G₁ C₁ hC₁ e₁, ← map_subtype_coloredEdgeSub G₂ C₂ hC₂ e₂, hsub]

end SigmoidRealization

end Papers.arxiv_2412_17468
