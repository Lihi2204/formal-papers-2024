module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahar Diskin, Anna Geisler, "Minimum degree
   k and k-connectedness usually arrive together", arXiv:2409.14398,
   https://arxiv.org/abs/2409.14398, DOI: https://doi.org/10.1016/j.disc.2025.114453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2409_14398.SufficientTheorem

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Hypercube Application and Intended-Domain Non-Vacuity (Diskin–Geisler, Section 1)

Application of Theorem 1 (`theorem_sufficient`) to the canonical $d$-dimensional binary hypercube
`SimpleGraph.hypercubeGraph d` (`PaperLib.Combinatorics.SimpleGraph.HammingGraph`), matching
`main.tex`, line 95, and verifying simultaneously that all
hypotheses of Theorem 1 are jointly inhabited on a genuine infinite family of non-degenerate
regular graphs:

1. **Harper/Hart edge-isoperimetric inequality (`hypercubeGraph_edgeBoundary_ge`)**: for every
   $U \subseteq V(Q^d)$, $e_{Q^d}(U, U^c) \ge |U| (d - \log_2 |U|)$.
2. **Hypercube hitting-time coincidence (`theorem_sufficient_hypercube`)**: for every $k \in
   \mathbb{N}$, in the random graph process on `SimpleGraph.hypercubeGraph m`, whp
   $\tau_k = \tau_{kc}$ (recovering Bollobás 1990 and Bollobás–Kohayakawa–Łuczak 1993 directly
   from `theorem_sufficient`).

## Main declarations

- `Papers.arxiv_2409_14398.hypercubeGraph_edgeBoundary_ge`,
  `Papers.arxiv_2409_14398.theorem_sufficient_hypercube`.

## Source correspondence

- `main.tex` (`arXiv:2409.14398`):
  - `l.95` (application of Theorem 1 to the hypercube $Q^d$ via Harper's edge-isoperimetric
    inequality): `hypercubeGraph_edgeBoundary_ge`, `theorem_sufficient_hypercube`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_14398

open SimpleGraph MeasureTheory ProbabilityTheory.RandomGraphProcess Filter
open scoped Finset Topology

section Hypercube

private lemma two_mul_log_two_le_entropy_gap {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    2 * x * Real.log 2 ≤ (x + y) * Real.log (x + y) - x * Real.log x - y * Real.log y := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · have hy_pos : 0 < y := hx_pos.trans_le hxy
    let g : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) - t * Real.log t
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (Real.log (1 + t) - Real.log t) t := by
      intro t ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      have h1t : (1 : ℝ) + t ≠ 0 := by linarith
      have h1 := ((hasDerivAt_id t).const_add (1 : ℝ)).mul
        (((hasDerivAt_id t).const_add (1 : ℝ)).log h1t)
      have h2 := (hasDerivAt_id t).mul ((hasDerivAt_id t).log ht0.ne')
      convert h1.sub h2 using 1
      · rfl
      · dsimp only [id]; field_simp [ht0.ne', h1t]; ring
    have hmono : MonotoneOn g (Set.Ici (1 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
      · exact fun t ht ↦ (hderiv t (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt
      · intro t ht
        exact (hderiv t (lt_of_lt_of_le zero_lt_one (interior_subset ht))).differentiableAt
          |>.differentiableWithinAt
      · intro t ht
        have ht1 : 1 ≤ t := interior_subset ht
        have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
        rw [(hderiv t ht0).deriv]
        exact sub_nonneg.mpr (Real.log_le_log ht0 (by linarith))
    have ht1 : 1 ≤ y / x := (one_le_div hx_pos).mpr hxy
    have hg1 : g 1 ≤ g (y / x) := hmono (show (1 : ℝ) ∈ Set.Ici 1 from le_rfl) ht1 ht1
    have hval1 : g 1 = 2 * Real.log 2 := by simp [g]; norm_num
    have hval_yx : x * g (y / x) =
        (x + y) * Real.log (x + y) - x * Real.log x - y * Real.log y := by
      have h1yx : 1 + y / x = (x + y) / x := by field_simp [hx_pos.ne']
      simp only [g, h1yx, Real.log_div (by linarith : x + y ≠ 0) hx_pos.ne',
        Real.log_div hy_pos.ne' hx_pos.ne']
      field_simp [hx_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left (hval1 ▸ hg1) hx_pos.le
    linarith

private lemma hypercubeGraph_edgeBoundary_step (d : ℕ) (U : Set (Fin (d + 1) → Bool)) :
    let U₀ : Set (Fin d → Bool) := {x | Fin.snoc (α := fun _ ↦ Bool) x false ∈ U}
    let U₁ : Set (Fin d → Bool) := {x | Fin.snoc (α := fun _ ↦ Bool) x true ∈ U}
    U.ncard = U₀.ncard + U₁.ncard ∧
    (((hypercubeGraph d).edgeBoundarySet U₀).ncard +
      ((hypercubeGraph d).edgeBoundarySet U₁).ncard +
      ((U₀ \ U₁).ncard + (U₁ \ U₀).ncard) ≤
    ((hypercubeGraph (d + 1)).edgeBoundarySet U).ncard) := by
  classical
  intro U₀ U₁
  have hsnoc_inj : ∀ b : Bool,
      Function.Injective (fun x : Fin d → Bool ↦ Fin.snoc (α := fun _ ↦ Bool) x b) := by
    intro b x y hxy
    funext i
    have h := congrFun hxy i.castSucc
    simpa [Fin.snoc_castSucc] using h
  have hU_part :
      U = (fun x ↦ Fin.snoc (α := fun _ ↦ Bool) x false) '' U₀ ∪
        (fun x ↦ Fin.snoc (α := fun _ ↦ Bool) x true) '' U₁ := by
    ext z
    constructor
    · intro hz
      have hsn : Fin.snoc (α := fun _ ↦ Bool) (Fin.init z) (z (Fin.last d)) = z :=
        Fin.snoc_init_self z
      cases hb : z (Fin.last d)
      · left; exact ⟨Fin.init z,
          by change Fin.snoc (α := fun _ ↦ Bool) (Fin.init z) false ∈ U; rwa [← hb, hsn],
          by rwa [← hb]⟩
      · right; exact ⟨Fin.init z,
          by change Fin.snoc (α := fun _ ↦ Bool) (Fin.init z) true ∈ U; rwa [← hb, hsn],
          by rwa [← hb]⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
  have hU_disj :
      Disjoint ((fun x ↦ Fin.snoc (α := fun _ ↦ Bool) x false) '' U₀)
        ((fun x ↦ Fin.snoc (α := fun _ ↦ Bool) x true) '' U₁) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, _, rfl⟩ ⟨y, _, hy⟩
    have h := congrFun hy (Fin.last d)
    simp [Fin.snoc_last] at h
  have hcardU : U.ncard = U₀.ncard + U₁.ncard := by
    rw [hU_part, Set.ncard_union_eq hU_disj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (hsnoc_inj false),
      Set.ncard_image_of_injective _ (hsnoc_inj true)]
  refine ⟨hcardU, ?_⟩
  let mapLayer : Bool → Sym2 (Fin d → Bool) → Sym2 (Fin (d + 1) → Bool) :=
    fun b ↦ Sym2.map (fun x ↦ Fin.snoc (α := fun _ ↦ Bool) x b)
  let mapCross : (Fin d → Bool) → Sym2 (Fin (d + 1) → Bool) :=
    fun x ↦ s(Fin.snoc (α := fun _ ↦ Bool) x false, Fin.snoc (α := fun _ ↦ Bool) x true)
  let E₀ : Set (Sym2 (Fin (d + 1) → Bool)) :=
    mapLayer false '' (hypercubeGraph d).edgeBoundarySet U₀
  let E₁ : Set (Sym2 (Fin (d + 1) → Bool)) :=
    mapLayer true '' (hypercubeGraph d).edgeBoundarySet U₁
  let Ec₀ : Set (Sym2 (Fin (d + 1) → Bool)) := mapCross '' (U₀ \ U₁)
  let Ec₁ : Set (Sym2 (Fin (d + 1) → Bool)) := mapCross '' (U₁ \ U₀)
  have hlast_layer : ∀ (b : Bool) (e : Sym2 (Fin d → Bool)) (v : Fin (d + 1) → Bool),
      v ∈ mapLayer b e → v (Fin.last d) = b := by
    intro b e v hv
    obtain ⟨w, _, rfl⟩ := Sym2.mem_map.mp hv
    simp [Fin.snoc_last]
  have hsub_layer : ∀ (b : Bool) (T : Set (Fin d → Bool)),
      (∀ x, x ∈ T ↔ Fin.snoc (α := fun _ ↦ Bool) x b ∈ U) →
      mapLayer b '' (hypercubeGraph d).edgeBoundarySet T ⊆
        (hypercubeGraph (d + 1)).edgeBoundarySet U := by
    rintro b T hT _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hadj, hcr⟩ := he
      obtain ⟨i, hi⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
      dsimp only at hi; subst hi
      change s(Fin.snoc (α := fun _ ↦ Bool) x b,
        Fin.snoc (α := fun _ ↦ Bool) (Function.update x i (!x i)) b) ∈
          (hypercubeGraph (d + 1)).edgeBoundarySet U
      refine ⟨hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i.castSucc, ?_⟩, ?_⟩
      · funext j
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i).symm]
        · by_cases hki : k = i
          · subst hki; simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_castSucc, Function.update_of_ne, hki]
      · simp only [Sym2.crosses_mk_iff] at hcr ⊢
        rcases hcr with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · exact Or.inl ⟨(hT _).mp hx, fun h ↦ hy ((hT _).mpr h)⟩
        · exact Or.inr ⟨(hT _).mp hy, fun h ↦ hx ((hT _).mpr h)⟩
  have hsub_cross : ∀ (x : Fin d → Bool),
      ((x ∈ U₀ ∧ x ∉ U₁) ∨ (x ∈ U₁ ∧ x ∉ U₀)) →
      mapCross x ∈ (hypercubeGraph (d + 1)).edgeBoundarySet U := by
    intro x hx
    refine ⟨hypercubeGraph_adj_iff_exists_update_not.mpr ⟨Fin.last d, ?_⟩, ?_⟩
    · funext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc]
    · rw [Sym2.crosses_mk_iff]
      exact hx
  have hE₀_sub : E₀ ⊆ (hypercubeGraph (d + 1)).edgeBoundarySet U :=
    hsub_layer false U₀ (fun _ ↦ Iff.rfl)
  have hE₁_sub : E₁ ⊆ (hypercubeGraph (d + 1)).edgeBoundarySet U :=
    hsub_layer true U₁ (fun _ ↦ Iff.rfl)
  have hEc₀_sub : Ec₀ ⊆ (hypercubeGraph (d + 1)).edgeBoundarySet U := by
    rintro _ ⟨x, hx, rfl⟩; exact hsub_cross x (Or.inl hx)
  have hEc₁_sub : Ec₁ ⊆ (hypercubeGraph (d + 1)).edgeBoundarySet U := by
    rintro _ ⟨x, hx, rfl⟩; exact hsub_cross x (Or.inr hx)
  have hd01 : Disjoint E₀ E₁ := Set.disjoint_left.mpr fun s ⟨e₀, _, hs₀⟩ ⟨e₁, _, hs₁⟩ ↦ by
    induction e₀ using Sym2.ind with
    | _ x y =>
      have h0 : (Fin.snoc (α := fun _ ↦ Bool) x false) (Fin.last d) = false := by
        simp [Fin.snoc_last]
      have h1 : (Fin.snoc (α := fun _ ↦ Bool) x false) (Fin.last d) = true :=
        hlast_layer true e₁ (Fin.snoc (α := fun _ ↦ Bool) x false)
          (hs₁.trans hs₀.symm ▸ Sym2.mem_mk_left _ _)
      rw [h0] at h1; exact Bool.false_ne_true h1
  have hd_layer_cross : ∀ (b : Bool) (E : Set (Sym2 (Fin d → Bool))) (S : Set (Fin d → Bool)),
      Disjoint (mapLayer b '' E) (mapCross '' S) := fun b E S ↦
    Set.disjoint_left.mpr fun s ⟨e, _, hse⟩ ⟨x, _, hsx⟩ ↦ by
      have h0 : (Fin.snoc (α := fun _ ↦ Bool) x (!b)) (Fin.last d) = b := by
        apply hlast_layer b e
        rw [hse, ← hsx]
        cases b
        · exact Sym2.mem_mk_right _ _
        · exact Sym2.mem_mk_left _ _
      simp [Fin.snoc_last] at h0
  have hd_cross : Disjoint Ec₀ Ec₁ := Set.disjoint_left.mpr fun s ⟨x, hx, hsx⟩ ⟨y, hy, hsy⟩ ↦ by
    have heq :
        s(Fin.snoc (α := fun _ ↦ Bool) x false, Fin.snoc (α := fun _ ↦ Bool) x true) =
        s(Fin.snoc (α := fun _ ↦ Bool) y false, Fin.snoc (α := fun _ ↦ Bool) y true) :=
      hsx.trans hsy.symm
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · have hxy : x = y := hsnoc_inj false h
      exact hx.2 (hxy ▸ hy.1)
    · have hc := congrFun h (Fin.last d); simp [Fin.snoc_last] at hc
  have hinj_cross : Function.Injective mapCross := fun x y heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hsnoc_inj false h
    · have hc := congrFun h (Fin.last d); simp [Fin.snoc_last] at hc
  have htot_sub : (E₀ ∪ E₁) ∪ (Ec₀ ∪ Ec₁) ⊆ (hypercubeGraph (d + 1)).edgeBoundarySet U :=
    Set.union_subset (Set.union_subset hE₀_sub hE₁_sub) (Set.union_subset hEc₀_sub hEc₁_sub)
  have hdisj_all : Disjoint (E₀ ∪ E₁) (Ec₀ ∪ Ec₁) :=
    Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_right.mpr ⟨hd_layer_cross false _ _, hd_layer_cross false _ _⟩,
       Set.disjoint_union_right.mpr ⟨hd_layer_cross true _ _, hd_layer_cross true _ _⟩⟩
  have hnc_tot : ((E₀ ∪ E₁) ∪ (Ec₀ ∪ Ec₁)).ncard =
      ((hypercubeGraph d).edgeBoundarySet U₀).ncard +
        ((hypercubeGraph d).edgeBoundarySet U₁).ncard +
        ((U₀ \ U₁).ncard + (U₁ \ U₀).ncard) := by
    rw [Set.ncard_union_eq hdisj_all (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hd01 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hd_cross (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Sym2.map.injective (hsnoc_inj false)),
      Set.ncard_image_of_injective _ (Sym2.map.injective (hsnoc_inj true)),
      Set.ncard_image_of_injective _ hinj_cross,
      Set.ncard_image_of_injective _ hinj_cross]
  exact hnc_tot ▸ Set.ncard_le_ncard htot_sub (Set.toFinite _)

/-- **Harper/Hart edge-isoperimetric inequality for the binary hypercube `Q^d`**: for every
vertex subset `U`, the edge boundary in `SimpleGraph.hypercubeGraph d` has size at least
`|U| * (d - log₂ |U|)`. -/
theorem hypercubeGraph_edgeBoundary_ge (d : ℕ) (U : Set (Fin d → Bool)) :
    (U.ncard : ℝ) * ((d : ℝ) - Real.log (U.ncard : ℝ) / Real.log 2) ≤
      (((hypercubeGraph d).edgeBoundarySet U).ncard : ℝ) := by
  induction d with
  | zero =>
    have hcard : U.ncard ≤ 1 := by
      have h1 : (Set.univ : Set (Fin 0 → Bool)).ncard = 1 := by simp
      exact h1 ▸ Set.ncard_le_ncard (Set.subset_univ U) (Set.toFinite _)
    have hlog0 : Real.log (U.ncard : ℝ) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h | h <;> simp [h]
    simp [hlog0]
  | succ d ih =>
    set U₀ : Set (Fin d → Bool) := {x | Fin.snoc (α := fun _ ↦ Bool) x false ∈ U}
    set U₁ : Set (Fin d → Bool) := {x | Fin.snoc (α := fun _ ↦ Bool) x true ∈ U}
    obtain ⟨hcardU, hbd⟩ := hypercubeGraph_edgeBoundary_step d U
    have hih₀ := ih U₀
    have hih₁ := ih U₁
    set a : ℝ := (U₀.ncard : ℝ)
    set b : ℝ := (U₁.ncard : ℝ)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiff_ge : |a - b| ≤ ((U₀ \ U₁).ncard : ℝ) + ((U₁ \ U₀).ncard : ℝ) := by
      have h1 : U₀.ncard ≤ U₁.ncard + (U₀ \ U₁).ncard := by
        have hsub : U₀ ⊆ U₁ ∪ (U₀ \ U₁) := fun x hx ↦ by
          by_cases h : x ∈ U₁; exacts [Or.inl h, Or.inr ⟨hx, h⟩]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      have h2 : U₁.ncard ≤ U₀.ncard + (U₁ \ U₀).ncard := by
        have hsub : U₁ ⊆ U₀ ∪ (U₁ \ U₀) := fun x hx ↦ by
          by_cases h : x ∈ U₀; exacts [Or.inl h, Or.inr ⟨hx, h⟩]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      have h1r : a ≤ b + ((U₀ \ U₁).ncard : ℝ) := by dsimp only [a, b]; exact_mod_cast h1
      have h2r : b ≤ a + ((U₁ \ U₀).ncard : ℝ) := by dsimp only [a, b]; exact_mod_cast h2
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (U₀ \ U₁).ncard,
        Nat.cast_nonneg (α := ℝ) (U₁ \ U₀).ncard]
    have hmin_gap :
        (a + b) - |a - b| ≤
          ((a + b) * Real.log (a + b) - a * Real.log a - b * Real.log b) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      rcases le_total a b with hab | hba
      · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
        have hgap := two_mul_log_two_le_entropy_gap (Nat.cast_nonneg _) hab
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
        have hgap := two_mul_log_two_le_entropy_gap (Nat.cast_nonneg _) hba
        rw [add_comm b a] at hgap
        linarith
    have hbd_r : (((hypercubeGraph d).edgeBoundarySet U₀).ncard : ℝ) +
        (((hypercubeGraph d).edgeBoundarySet U₁).ncard : ℝ) +
        (((U₀ \ U₁).ncard : ℝ) + ((U₁ \ U₀).ncard : ℝ)) ≤
        (((hypercubeGraph (d + 1)).edgeBoundarySet U).ncard : ℝ) := by exact_mod_cast hbd
    have hU_r : (U.ncard : ℝ) = a + b := by dsimp only [a, b]; exact_mod_cast hcardU
    rw [hU_r, Nat.cast_succ]
    have halg : (a + b) * ((d : ℝ) + 1 - Real.log (a + b) / Real.log 2) =
        a * ((d : ℝ) - Real.log a / Real.log 2) + b * ((d : ℝ) - Real.log b / Real.log 2) +
        ((a + b) - ((a + b) * Real.log (a + b) - a * Real.log a - b * Real.log b) /
          Real.log 2) := by
      field_simp [hlog2.ne']; ring
    linarith

/-- Instantiating `theorem_sufficient` directly on the canonical $m$-dimensional binary hypercube
sequence `SimpleGraph.hypercubeGraph m` establishes that for every constant $k \in \mathbb{N}$,
the hitting times of minimum degree at least $k$ and $k$-vertex-connectivity coincide whp in the
random graph process on $Q^m$. -/
theorem theorem_sufficient_hypercube (k : ℕ) :
    Tendsto (fun m ↦
      (edgeOrderMeasure (hypercubeGraph m)).real
        {π | hittingTime (hypercubeGraph m)
            {H : SimpleGraph (Fin m → Bool) | ∀ [DecidableRel H.Adj], k ≤ H.minDegree} π =
          hittingTime (hypercubeGraph m)
            {H : SimpleGraph (Fin m → Bool) | H.IsVertexConnected k} π})
      atTop (𝓝 1) := by
  obtain ⟨ε₀, hε₀_pos, hthm⟩ := theorem_sufficient.{0}
  let ε : ℝ := min (1 / 4) (ε₀ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_lt : ε < ε₀ := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨C, hC_pos, hC_apply⟩ := hthm ε hε_pos hε_lt k 1 zero_lt_one
  refine hC_apply (fun m ↦ hypercubeGraph m) (d := fun m ↦ m) (a := 1 / 2) (by norm_num)
    tendsto_id ?_ ?_ ?_ ?_
  · have hcard : ∀ m : ℕ, (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := fun m ↦ by
      simp [Fintype.card_pi, Finset.prod_const]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hgrow : Tendsto (fun m : ℕ ↦ Real.exp (((Real.log 2 / 2) * (m : ℝ))) / (m : ℝ))
        atTop atTop := by
      have h1 := (Real.tendsto_exp_div_pow_atTop 1).comp
        (Filter.Tendsto.const_mul_atTop (by positivity : 0 < Real.log 2 / 2)
          tendsto_natCast_atTop_atTop)
      have h2 := Filter.Tendsto.const_mul_atTop (by positivity : 0 < Real.log 2 / 2) h1
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Function.comp_apply, pow_one]
      field_simp [hm0, hlog2.ne']
    filter_upwards [hgrow.eventually_ge_atTop 1, eventually_ge_atTop 1] with m hm hm1
    rw [hcard m, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.rpow_def_of_pos (by positivity)]
    have hexp_eq : Real.log ((2 : ℝ) ^ m) * (1 / 2) = (Real.log 2 / 2) * (m : ℝ) := by
      rw [Real.log_pow]; ring
    rw [hexp_eq]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hle := (le_div_iff₀ hm_pos).mp hm
    linarith
  · exact Eventually.of_forall fun m ↦ isRegularOfDegree_hypercubeGraph m
  · refine Eventually.of_forall fun m U hU ↦ ?_
    rcases Nat.eq_zero_or_pos U.ncard with h0 | hpos
    · simp [h0]
    · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
      have h2le : (2 : ℝ) * (U.ncard : ℝ) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast (hcard ▸ hU)
      have hlog_le : Real.log (U.ncard : ℝ) / Real.log 2 ≤ (m : ℝ) - 1 := by
        rw [div_le_iff₀ hlog2]
        have h1 : Real.log ((2 : ℝ) * (U.ncard : ℝ)) ≤ Real.log ((2 : ℝ) ^ m) :=
          Real.log_le_log (by positivity) h2le
        rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr hpos).ne', Real.log_pow] at h1
        linarith
      have hmul := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ (m : ℝ) -
        Real.log (U.ncard : ℝ) / Real.log 2) (Nat.cast_nonneg (α := ℝ) U.ncard)
      linarith [hypercubeGraph_edgeBoundary_ge m U]
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hcard : ∀ m : ℕ, (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := fun m ↦ by
      simp [Fintype.card_pi, Finset.prod_const]
    have hlog_o : Tendsto (fun m : ℕ ↦
        Real.log (C * Real.log 2 * (m : ℝ) ^ 2) / (Real.log 2 * (m : ℝ))) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun m : ℕ ↦ Real.log (C * Real.log 2) / (Real.log 2 * (m : ℝ)))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.Tendsto.const_mul_atTop hlog2 tendsto_natCast_atTop_atTop)
      have ht2 : Tendsto (fun m : ℕ ↦ (2 / Real.log 2) * (Real.log (m : ℝ) / (m : ℝ)))
          atTop (𝓝 0) := by
        have hbase_r : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have hbase : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
          hbase_r.comp tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.mul hbase
      have h1 : Tendsto (fun m : ℕ ↦
          Real.log (C * Real.log 2) / (Real.log 2 * (m : ℝ)) +
            (2 / Real.log 2) * (Real.log (m : ℝ) / (m : ℝ))) atTop (𝓝 0) := by
        simpa using ht1.add ht2
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      rw [Real.log_mul (mul_pos hC_pos hlog2).ne' (pow_pos hm_pos 2).ne', Real.log_pow]
      field_simp [hlog2.ne', hm_pos.ne']; ring
    filter_upwards [hlog_o.eventually (gt_mem_nhds hε_pos), eventually_ge_atTop 1] with
      m hm hm1 U hU
    rcases Nat.eq_zero_or_pos U.ncard with h0 | hpos
    · simp [h0]
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      rw [hcard m, Real.log_pow] at hU
      have hU' : (U.ncard : ℝ) ≤ C * Real.log 2 * (m : ℝ) ^ 2 := by
        calc (U.ncard : ℝ) ≤ C * (m : ℝ) * ((m : ℝ) * Real.log 2) := hU
          _ = C * Real.log 2 * (m : ℝ) ^ 2 := by ring
      have hlog_U : Real.log (U.ncard : ℝ) ≤ Real.log (C * Real.log 2 * (m : ℝ) ^ 2) :=
        Real.log_le_log (Nat.cast_pos.mpr hpos) hU'
      have hlog_div : Real.log (U.ncard : ℝ) / Real.log 2 ≤ ε * (m : ℝ) := by
        rw [div_le_iff₀ hlog2]
        have hlt := (div_lt_iff₀ (mul_pos hlog2 hm_pos)).mp hm
        linarith
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith : (1 - ε) * (m : ℝ) ≤ (m : ℝ) - Real.log (U.ncard : ℝ) / Real.log 2)
        (Nat.cast_nonneg (α := ℝ) U.ncard)
      linarith [hypercubeGraph_edgeBoundary_ge m U]

end Hypercube

end Papers.arxiv_2409_14398
