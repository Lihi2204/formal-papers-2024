module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, Oleg Verbitsky, Maksim
   Zhukovskii, "New Bounds for the Optimal Density of Covering Single-Insertion Codes via the
   Turán Density", arXiv:2409.06425 (v3), https://arxiv.org/abs/2409.06425, DOI:
   https://doi.org/10.1109/tit.2025.3557393. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CoveringSystem
public import Papers.arxiv_2409_06425.Defs

import PaperLib.Combinatorics.Hypergraph.CoveringSystemBounds
import PaperLib.Combinatorics.Hypergraph.CoveringSystemGraph
import PaperLib.Combinatorics.Hypergraph.TuranSystem.UpperBound
import Papers.arxiv_2409_06425.AnalyticLimit

/-!
# Covering Insertion Codes and Turán Systems (`t(k, r) = s^\star([0, 1], k, r)`)

This module formalizes Section 5 of Oleg Pikhurko, Oleg Verbitsky, and Maksim Zhukovskii,
*New bounds for the optimal density of covering single-insertion codes via the Turán density*
(`arXiv:2409.06425v3`, `cover-arxiv-3.tex`), establishing the exact
analytic bridge between extremal Turán `(n, k, r)`-systems and symmetric covering
`(k - r)`-insertion codes, together with the resulting asymptotic and concrete small-`r` upper
bounds:

1. **Discrete Turán-to-covering-code conversion**:
   `turanCodeOfHypergraph`, `isSymmetric_turanCodeOfHypergraph`,
   `isCoveringCode_turanCodeOfHypergraph`, and `card_turanCodeOfHypergraph_le`.
2. **Analytic characterization of Turán density and comparison with
   covering density**:
   `symmAnalyticCoveringDensity_le_turanSystemDensity`,
   `turanSystemDensity_le_symmAnalyticCoveringDensity`,
   `turanSystemDensity_eq_symmAnalyticCoveringDensity`, and
   `coveringDensity_le_turanSystemDensity`.
3. **Asymptotic single-insertion upper bounds (`\label{cor:OP}` and `\label{eq:Lev-Lenz}`)**:
   `coveringDensity_succ_le_four_nine_one_one_div`,
   `eventually_coveringDensity_succ_le_four_nine_one_one_div`,
   `coveringDensity_succ_le_six_two_three_nine_div`, and `coveringDensity_succ_le_seven_div`.
4. **Concrete small-`r` constructions and bounds (`r = 2` and `\label{eq:r=3}`)**:
   `binaryPartitionCode`, `measurableSet_binaryPartitionCode`, `isSymmetric_binaryPartitionCode`,
   `isCoveringCode_binaryPartitionCode`, `measureReal_binaryPartitionCode`,
   `symmAnalyticCoveringDensity_three_two_le`, `symmAnalyticCoveringDensity_three_two`,
   `coveringDensity_three_two_le`, and `coveringDensity_four_three_le`.

## Main declarations

- `Papers.arxiv_2409_06425.turanCodeOfHypergraph`
- `Papers.arxiv_2409_06425.isSymmetric_turanCodeOfHypergraph`
- `Papers.arxiv_2409_06425.isCoveringCode_turanCodeOfHypergraph`
- `Papers.arxiv_2409_06425.card_turanCodeOfHypergraph_le`
- `Papers.arxiv_2409_06425.symmAnalyticCoveringDensity_le_turanSystemDensity`
- `Papers.arxiv_2409_06425.turanSystemDensity_le_symmAnalyticCoveringDensity`
- `Papers.arxiv_2409_06425.turanSystemDensity_eq_symmAnalyticCoveringDensity`
- `Papers.arxiv_2409_06425.coveringDensity_le_turanSystemDensity`
- `Papers.arxiv_2409_06425.coveringDensity_succ_le_four_nine_one_one_div`
- `Papers.arxiv_2409_06425.eventually_coveringDensity_succ_le_four_nine_one_one_div`
- `Papers.arxiv_2409_06425.coveringDensity_succ_le_six_two_three_nine_div`
- `Papers.arxiv_2409_06425.coveringDensity_succ_le_seven_div`
- `Papers.arxiv_2409_06425.binaryPartitionCode`
- `Papers.arxiv_2409_06425.isCoveringCode_binaryPartitionCode`
- `Papers.arxiv_2409_06425.measureReal_binaryPartitionCode`
- `Papers.arxiv_2409_06425.symmAnalyticCoveringDensity_three_two`
- `Papers.arxiv_2409_06425.coveringDensity_three_two_le`
- `Papers.arxiv_2409_06425.coveringDensity_four_three_le`

## Source correspondence

- `\label{eq:Lev-Lenz}` upper bound (Section 1, lines 162–165):
  `coveringDensity_succ_le_seven_div`.
- `\label{eq:s-t}` & `\label{cor:s-t}` (Section 1, line 185; Section 5, lines 571–573):
  `coveringDensity_le_turanSystemDensity`.
- `\label{eq:Cn}` (Section 5, lines 517–534): `turanCodeOfHypergraph`,
  `turanCodeOfHypergraph_def`, `mem_turanCodeOfHypergraph_iff`,
  `isSymmetric_turanCodeOfHypergraph`, `isCoveringCode_turanCodeOfHypergraph`,
  `card_turanCodeOfHypergraph_le`.
- `\label{thm:t-limit}` (Section 5, lines 512–561):
  `symmAnalyticCoveringDensity_le_turanSystemDensity`,
  `turanSystemDensity_le_symmAnalyticCoveringDensity`,
  `turanSystemDensity_eq_symmAnalyticCoveringDensity`.
- `\label{cor:OP}` (Section 5, lines 593–602):
  `coveringDensity_succ_le_six_two_three_nine_div`,
  `coveringDensity_succ_le_four_nine_one_one_div`,
  `eventually_coveringDensity_succ_le_four_nine_one_one_div`.
- Section 5 `r = 2` construction and exact density (lines 604–623):
  `binaryPartitionCode`, `measurableSet_binaryPartitionCode`, `isSymmetric_binaryPartitionCode`,
  `isCoveringCode_binaryPartitionCode`, `measureReal_binaryPartitionCode`,
  `symmAnalyticCoveringDensity_three_two_le`, `symmAnalyticCoveringDensity_three_two`,
  `coveringDensity_three_two_le`.
- `\label{eq:r=3}` upper bound (Section 5, lines 630–639): `coveringDensity_four_three_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2409_06425

/-! ### 1. Converting Turán `(n, k, r)`-systems into symmetric covering codes -/

/-- The discrete code `C_n ⊆ (Fin n)^r` associated to an `r`-uniform hypergraph `H` on `Fin n`,
consisting of all injective `r`-tuples whose image is an edge of `H` together with all
non-injective `r`-tuples. -/
def turanCodeOfHypergraph {n r : ℕ} (H : TauCeti.UniformHypergraph r (Fin n)) :
    Finset (Fin r → Fin n) :=
  Finset.univ.filter fun x : Fin r → Fin n ↦
    (Function.Injective x ∧ Finset.univ.image x ∈ H.edges) ∨ ¬ Function.Injective x

theorem turanCodeOfHypergraph_def {n r : ℕ} (H : TauCeti.UniformHypergraph r (Fin n)) :
    turanCodeOfHypergraph H =
      Finset.univ.filter fun x : Fin r → Fin n ↦
        (Function.Injective x ∧ Finset.univ.image x ∈ H.edges) ∨ ¬ Function.Injective x := rfl

@[simp, grind =]
theorem mem_turanCodeOfHypergraph_iff {n r : ℕ} {H : TauCeti.UniformHypergraph r (Fin n)}
    {x : Fin r → Fin n} :
    x ∈ turanCodeOfHypergraph H ↔
      (Function.Injective x ∧ Finset.univ.image x ∈ H.edges) ∨ ¬ Function.Injective x := by
  simp [turanCodeOfHypergraph_def]

/-- For every `r`-uniform hypergraph `H` on `Fin n`, `turanCodeOfHypergraph H` is symmetric under
coordinate permutations. -/
theorem isSymmetric_turanCodeOfHypergraph {n r : ℕ}
    (H : TauCeti.UniformHypergraph r (Fin n)) :
    IsSymmetric (turanCodeOfHypergraph H : Set (Fin r → Fin n)) := by
  rw [isSymmetric_iff]
  intro σ x hx
  have hinj_iff : Function.Injective (x ∘ σ) ↔ Function.Injective x :=
    ⟨fun h i j hij ↦ σ.symm.injective (h (by simpa [Function.comp_apply] using hij)),
     fun h ↦ h.comp σ.injective⟩
  have himg_eq : Finset.univ.image (x ∘ σ) = Finset.univ.image x := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
  rw [Finset.mem_coe, mem_turanCodeOfHypergraph_iff] at hx ⊢
  rwa [hinj_iff, himg_eq]

private lemma image_univ_orderEmbOfFin {m r : ℕ} (S : Finset (Fin m)) (hS : #S = r) :
    Finset.univ.image (S.orderEmbOfFin hS) = S :=
  Finset.eq_of_subset_of_card_le
    (fun v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem S hS i)
    (by
      rw [Finset.card_image_of_injective _ (S.orderEmbOfFin hS).injective,
        Finset.card_univ, Fintype.card_fin, hS])

/-- For `2 ≤ r` and `r ≤ k`, if `H` is a Turán `(n, k, r)`-system on `Fin n`, then
`turanCodeOfHypergraph H` is a covering `(k - r)`-insertion code over `Fin n`. -/
theorem isCoveringCode_turanCodeOfHypergraph {n k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {H : TauCeti.UniformHypergraph r (Fin n)} (hH : PaperLib.UniformHypergraph.IsTuranSystem H k) :
    IsCoveringCode k r (turanCodeOfHypergraph H : Set (Fin r → Fin n)) := by
  rw [isCoveringCode_iff]
  intro a
  by_cases ha : Function.Injective a
  · let K : Finset (Fin n) := Finset.univ.image a
    have hKcard : #K = k := by
      rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
    obtain ⟨e, heH, heK⟩ := PaperLib.UniformHypergraph.isTuranSystem_iff.mp hH K hKcard
    let S : Finset (Fin k) := Finset.univ.filter fun i ↦ a i ∈ e
    have hSimg : S.image a = e := by
      ext v
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun hv ↦ ?_⟩
      rcases Finset.mem_image.mp (heK hv) with ⟨i, _, hEq⟩
      exact ⟨i, hEq.symm ▸ hv, hEq⟩
    have hScard : #S = r := by
      rw [← Finset.card_image_of_injective S ha, hSimg, H.edge_card e heH]
    let ι : Fin r ↪o Fin k := S.orderEmbOfFin hScard
    refine ⟨a ∘ ι, ?_, ι, rfl⟩
    rw [Finset.mem_coe, mem_turanCodeOfHypergraph_iff]
    refine Or.inl ⟨ha.comp ι.injective, ?_⟩
    rw [← Finset.image_image, image_univ_orderEmbOfFin S hScard, hSimg]
    exact heH
  · have hex : ∃ i j : Fin k, a i = a j ∧ i ≠ j := by
      by_contra! h
      exact ha h
    rcases hex with ⟨i, j, haij, hij⟩
    let P : Finset (Fin k) := {i, j}
    have hPcard : #P = 2 := Finset.card_pair hij
    have hcompl : r - 2 ≤ #((Finset.univ : Finset (Fin k)) \ P) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ,
        Fintype.card_fin, hPcard]
      omega
    obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hcompl
    have hdisj : Disjoint P Q := disjoint_sdiff_self_right.mono_right hQsub
    let S : Finset (Fin k) := P ∪ Q
    have hScard : #S = r := by
      rw [Finset.card_union_of_disjoint hdisj, hPcard, hQcard]
      omega
    let ι : Fin r ↪o Fin k := S.orderEmbOfFin hScard
    have hi_img : i ∈ Finset.univ.image ι := by
      rw [image_univ_orderEmbOfFin S hScard]
      exact Finset.mem_union_left Q (Finset.mem_insert_self i {j})
    have hj_img : j ∈ Finset.univ.image ι := by
      rw [image_univ_orderEmbOfFin S hScard]
      exact Finset.mem_union_left Q (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    rcases Finset.mem_image.mp hi_img with ⟨u, _, hu⟩
    rcases Finset.mem_image.mp hj_img with ⟨v, _, hv⟩
    refine ⟨a ∘ ι, ?_, ι, rfl⟩
    rw [Finset.mem_coe, mem_turanCodeOfHypergraph_iff]
    refine Or.inr fun hinj ↦ hij ?_
    have huv : u = v := hinj (by simp [Function.comp_apply, hu, hv, haij])
    rw [← hu, ← hv, huv]

private lemma card_injective_image_eq_le {n r : ℕ} {e : Finset (Fin n)} (he : #e = r) :
    #(Finset.univ.filter fun x : Fin r → Fin n ↦
      Function.Injective x ∧ Finset.univ.image x = e) ≤ r.factorial := by
  let B := Finset.univ.filter fun x : Fin r → Fin n ↦
    Function.Injective x ∧ Finset.univ.image x = e
  let φ : ↥e ≃ Fin r := e.equivFinOfCardEq he
  let F : ↥B → Equiv.Perm (Fin r) := fun x ↦
    let hx := (Finset.mem_filter.mp x.2).2
    let g : Fin r → Fin r := fun i ↦
      φ ⟨x.1 i, hx.2 ▸ Finset.mem_image_of_mem x.1 (Finset.mem_univ i)⟩
    have hginj : Function.Injective g := fun i j hij ↦
      hx.1 (Subtype.ext_iff.mp (φ.injective hij))
    Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  have hFinj : Function.Injective F := fun x y hEq ↦ Subtype.ext <| funext fun i ↦ by
    have hi : F x i = F y i := congrArg (fun σ : Equiv.Perm (Fin r) ↦ σ i) hEq
    exact Subtype.ext_iff.mp (φ.injective hi)
  calc #B
      = Fintype.card ↥B := (Fintype.card_coe B).symm
    _ ≤ Fintype.card (Equiv.Perm (Fin r)) := Fintype.card_le_of_injective F hFinj
    _ = r.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

private lemma card_not_injective_fin (r n : ℕ) :
    #(Finset.univ.filter fun x : Fin r → Fin n ↦ ¬ Function.Injective x) =
      n ^ r - n.descFactorial r := by
  let I : Finset (Fin r → Fin n) := Finset.univ.filter Function.Injective
  let NI : Finset (Fin r → Fin n) := Finset.univ.filter fun x ↦ ¬ Function.Injective x
  have hIcard : #I = n.descFactorial r := by
    calc #I
        = Fintype.card (Fin r ↪ Fin n) := by
          refine Finset.card_bij (fun ρ hρ ↦ ⟨ρ, (Finset.mem_filter.mp hρ).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ funext fun i ↦ congrArg (fun f : Fin r ↪ Fin n ↦ f i) h)
            (fun f _ ↦ ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.injective⟩, by ext; rfl⟩)
      _ = n.descFactorial r := by
          rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin r → Fin n))) (p := Function.Injective)
  have huniv : #(Finset.univ : Finset (Fin r → Fin n)) = n ^ r := by
    simp [Fintype.card_pi, Fintype.card_fin]
  change #I + #NI = #(Finset.univ : Finset (Fin r → Fin n)) at hsum
  change #NI = n ^ r - n.descFactorial r
  omega

/-- The cardinality of `turanCodeOfHypergraph H` is at most
`#H.edges * r! + (n^r - n.descFactorial r)`. -/
theorem card_turanCodeOfHypergraph_le {n r : ℕ}
    (H : TauCeti.UniformHypergraph r (Fin n)) :
    (turanCodeOfHypergraph H).card ≤ #H.edges * r.factorial + (n ^ r - n.descFactorial r) := by
  let A₁ : Finset (Fin r → Fin n) := Finset.univ.filter fun x ↦
    Function.Injective x ∧ Finset.univ.image x ∈ H.edges
  let A₂ : Finset (Fin r → Fin n) := Finset.univ.filter fun x ↦ ¬ Function.Injective x
  have hunion : turanCodeOfHypergraph H = A₁ ∪ A₂ := by
    ext x
    simp [mem_turanCodeOfHypergraph_iff, A₁, A₂]
  have hA₁_sub : A₁ ⊆ H.edges.biUnion (fun e ↦
      Finset.univ.filter fun x : Fin r → Fin n ↦
        Function.Injective x ∧ Finset.univ.image x = e) := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx_inj, hx_mem⟩
    exact Finset.mem_biUnion.mpr ⟨Finset.univ.image x, hx_mem,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_inj, rfl⟩⟩
  have hA₁_le : #A₁ ≤ #H.edges * r.factorial := by
    calc #A₁
        ≤ #(H.edges.biUnion fun e ↦ Finset.univ.filter fun x : Fin r → Fin n ↦
            Function.Injective x ∧ Finset.univ.image x = e) := Finset.card_le_card hA₁_sub
      _ ≤ ∑ e ∈ H.edges, #(Finset.univ.filter fun x : Fin r → Fin n ↦
            Function.Injective x ∧ Finset.univ.image x = e) := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ H.edges, r.factorial :=
            Finset.sum_le_sum fun e he ↦ card_injective_image_eq_le (H.edge_card e he)
      _ = #H.edges * r.factorial := by rw [Finset.sum_const, smul_eq_mul]
  rw [hunion]
  exact (Finset.card_union_le A₁ A₂).trans (by rw [card_not_injective_fin]; omega)

/-! ### 2. Analytic characterization of Turán density (`t(k, r) = s^\star([0, 1], k, r)`) -/

private lemma turanSystemDensity_one_right {k : ℕ} (hk : 1 ≤ k) :
    PaperLib.UniformHypergraph.turanSystemDensity k 1 = 1 := by
  refine le_antisymm (PaperLib.UniformHypergraph.turanSystemDensity_le_one k 1) ?_
  have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 - k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((k : ℝ) - 1) / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds (x := (k : ℝ) - 1).div_atTop tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    field_simp [hn0]
    ring
  refine le_of_tendsto_of_tendsto hlim
    (PaperLib.UniformHypergraph.tendsto_turanSystemNumber_div_choose k 1) ?_
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  rw [PaperLib.UniformHypergraph.turanSystemNumber_one_right hk hn, Nat.choose_one_right]

private lemma tendsto_sub_descFactorial_div_pow (r : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n ^ r - n.descFactorial r : ℕ) : ℝ) / (n : ℝ) ^ r)
      atTop (𝓝 0) := by
  have hdesc : Tendsto (fun n : ℕ ↦ (n.descFactorial r : ℝ) / (n : ℝ) ^ r) atTop (𝓝 1) := by
    have h := TauCeti.UniformHypergraph.tendsto_factorial_mul_choose_div_pow r
    refine h.congr' <| Filter.Eventually.of_forall fun n ↦ ?_
    dsimp only
    have hfac : (n.descFactorial r : ℝ) = (r.factorial : ℝ) * (n.choose r : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n r
    rw [hfac]
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hdesc
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hpow_ne : (n : ℝ) ^ r ≠ 0 := by positivity
  rw [Nat.cast_sub (Nat.descFactorial_le_pow n r), Nat.cast_pow, sub_div, div_self hpow_ne]

/-- For all positive integers `r ≤ k`, the symmetric analytic covering density over `[0, 1]` is at
most the Turán system density: `s^\star([0, 1], k, r) ≤ t(k, r)`. -/
theorem symmAnalyticCoveringDensity_le_turanSystemDensity {k r : ℕ} (hr : 0 < r)
    (hrk : r ≤ k) :
    symmAnalyticCoveringDensity unitIntervalMeasure k r ≤
      PaperLib.UniformHypergraph.turanSystemDensity k r := by
  rcases eq_or_lt_of_le (show 1 ≤ r by omega) with rfl | hr2
  · rw [turanSystemDensity_one_right hrk]
    exact symmAnalyticCoveringDensity_le_one unitIntervalMeasure hrk
  · have hlim1 := PaperLib.UniformHypergraph.tendsto_factorial_mul_turanSystemNumber_div_pow k r
    have hlim2 := tendsto_sub_descFactorial_div_pow r
    have hRHS : Tendsto (fun n : ℕ ↦
        (r.factorial : ℝ) * (PaperLib.UniformHypergraph.turanSystemNumber k r n : ℝ) /
            (n : ℝ) ^ r +
          ((n ^ r - n.descFactorial r : ℕ) : ℝ) / (n : ℝ) ^ r)
        atTop (𝓝 (PaperLib.UniformHypergraph.turanSystemDensity k r)) := by
      simpa using hlim1.add hlim2
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hRHS ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨H, hHT, hHcard⟩ :=
      PaperLib.UniformHypergraph.exists_isTuranSystem_card_edges_eq_turanSystemNumber
        (k := k) (r := r) (n := n) (Or.inl hrk)
    let C := turanCodeOfHypergraph H
    have hCcov : IsCoveringCode k r (C : Set (Fin r → Fin n)) :=
      isCoveringCode_turanCodeOfHypergraph hr2 hrk hHT
    have hCsym : IsSymmetric (C : Set (Fin r → Fin n)) :=
      isSymmetric_turanCodeOfHypergraph H
    obtain ⟨D, hDmeas, hDcov, hDsym_imp, hDμ⟩ := exists_unitInterval_code_of_finset hn C hCcov
    have hle1 : symmAnalyticCoveringDensity unitIntervalMeasure k r ≤
        (C.card : ℝ) / (n : ℝ) ^ r :=
      (symmAnalyticCoveringDensity_le_measureReal unitIntervalMeasure hDmeas.nullMeasurableSet
        (hDsym_imp hCsym) hDcov).trans_eq hDμ
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ r := by positivity
    have hcard_le : (C.card : ℝ) ≤
        (r.factorial : ℝ) * (PaperLib.UniformHypergraph.turanSystemNumber k r n : ℝ) +
          ((n ^ r - n.descFactorial r : ℕ) : ℝ) := by
      have hnat := card_turanCodeOfHypergraph_le H
      rw [hHcard, mul_comm] at hnat
      exact_mod_cast hnat
    exact hle1.trans ((div_le_div_of_nonneg_right hcard_le hpow_pos.le).trans_eq (add_div _ _ _))

private noncomputable def inducedTuranHypergraph {X : Type*} {n r : ℕ}
    (C : Set (Fin r → X)) (y : Fin n → X) : TauCeti.UniformHypergraph r (Fin n) := by
  classical
  exact
    { edges := (Finset.univ : Finset (Fin n)).powersetCard r |>.filter fun e ↦
        ∃ x : Fin r → Fin n, Function.Injective x ∧ Finset.univ.image x = e ∧ y ∘ x ∈ C
      edge_card := fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2 }

private lemma isTuranSystem_inducedTuranHypergraph {X : Type*} {n k r : ℕ}
    {C : Set (Fin r → X)} (hCcov : IsCoveringCode k r C) (y : Fin n → X) :
    PaperLib.UniformHypergraph.IsTuranSystem (inducedTuranHypergraph C y) k := by
  classical
  rw [PaperLib.UniformHypergraph.isTuranSystem_iff]
  intro K hK
  let κ : Fin k ↪o Fin n := K.orderEmbOfFin hK
  obtain ⟨z, hzC, hcov⟩ := (isCoveringCode_iff k r C).mp hCcov (y ∘ κ)
  obtain ⟨ι, hι⟩ := (covers_def z (y ∘ κ)).mp hcov
  let x : Fin r → Fin n := κ ∘ ι
  have hx_inj : Function.Injective x := κ.injective.comp ι.injective
  let e : Finset (Fin n) := Finset.univ.image x
  have he_card : #e = r := by
    rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
  have he_sub : e ⊆ K := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    exact Finset.orderEmbOfFin_mem K hK (ι i)
  have hyx : y ∘ x ∈ C := by
    change (y ∘ κ) ∘ ι ∈ C
    rwa [hι]
  refine ⟨e, ?_, he_sub⟩
  dsimp only [inducedTuranHypergraph]
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he_card⟩, x, hx_inj, rfl, hyx⟩

private lemma mem_edges_inducedTuranHypergraph_iff {X : Type*} {n r : ℕ}
    {C : Set (Fin r → X)} (hCsym : IsSymmetric C) (y : Fin n → X)
    {e : Finset (Fin n)} (he : #e = r) :
    e ∈ (inducedTuranHypergraph C y).edges ↔ y ∘ (e.orderEmbOfFin he) ∈ C := by
  classical
  dsimp only [inducedTuranHypergraph]
  rw [Finset.mem_filter]
  refine ⟨fun ⟨_, x, hx_inj, hx_img, hyx⟩ ↦ ?_, fun hyι ↦ ?_⟩
  · let ι_e : Fin r ↪o Fin n := e.orderEmbOfFin he
    have hex : ∀ j : Fin r, ∃ i : Fin r, x i = ι_e j := fun j ↦ by
      have hmem : ι_e j ∈ Finset.univ.image x := hx_img.symm ▸ Finset.orderEmbOfFin_mem e he j
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    let g : Fin r → Fin r := fun j ↦ (hex j).choose
    have hg_inj : Function.Injective g := fun j₁ j₂ hEq ↦ by
      have h1 : x (g j₁) = x (g j₂) := congrArg x hEq
      rw [(hex j₁).choose_spec, (hex j₂).choose_spec] at h1
      exact ι_e.injective h1
    let σ : Equiv.Perm (Fin r) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    have hcomp : x ∘ σ = ⇑ι_e := funext fun j ↦ (hex j).choose_spec
    rw [← hcomp, ← Function.comp_assoc]
    exact (isSymmetric_iff C).mp hCsym σ (y ∘ x) hyx
  · exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he⟩,
      ⇑(e.orderEmbOfFin he), (e.orderEmbOfFin he).injective, image_univ_orderEmbOfFin e he, hyι⟩

private lemma card_edges_inducedTuranHypergraph_eq_sum {X : Type*} {n r : ℕ}
    {C : Set (Fin r → X)} (hCsym : IsSymmetric C) (y : Fin n → X) :
    (#(inducedTuranHypergraph C y).edges : ℝ≥0∞) =
      ∑ e ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).attach,
        Set.indicator
          ((fun z : Fin n → X ↦ z ∘ (e.1.orderEmbOfFin (Finset.mem_powersetCard.mp e.2).2)) ⁻¹' C)
          (fun _ ↦ (1 : ℝ≥0∞)) y := by
  classical
  let E := (Finset.univ : Finset (Fin n)).powersetCard r
  have hsub : (inducedTuranHypergraph C y).edges =
      E.filter (fun e ↦ e ∈ (inducedTuranHypergraph C y).edges) := by
    ext e
    rw [Finset.mem_filter]
    exact ⟨fun he ↦ ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ e, (inducedTuranHypergraph C y).edge_card e he⟩, he⟩, And.right⟩
  rw [hsub, Finset.card_filter, ← Finset.sum_attach E]
  push_cast
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hiff := mem_edges_inducedTuranHypergraph_iff hCsym y (Finset.mem_powersetCard.mp e.2).2
  by_cases h : y ∘ (e.1.orderEmbOfFin (Finset.mem_powersetCard.mp e.2).2) ∈ C
  · have hmem : e.1 ∈ (inducedTuranHypergraph C y).edges := hiff.mpr h
    simp [h, hmem]
  · have hmem : e.1 ∉ (inducedTuranHypergraph C y).edges := fun hm ↦ h (hiff.mp hm)
    simp [h, hmem]

/-- Over any probability space `(X, μ)` and integers `r ≤ k`, the Turán system density is at most
the symmetric analytic covering density: `t(k, r) ≤ s^\star(X, k, r)`. -/
theorem turanSystemDensity_le_symmAnalyticCoveringDensity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {k r : ℕ} (hrk : r ≤ k) :
    PaperLib.UniformHypergraph.turanSystemDensity k r ≤ symmAnalyticCoveringDensity μ k r := by
  rw [symmAnalyticCoveringDensity_eq_sInf_measurableSet]
  refine le_csInf ⟨_, Set.univ, MeasurableSet.univ, isSymmetric_univ, isCoveringCode_univ hrk,
    rfl⟩ ?_
  rintro _ ⟨C, hCmeas, hCsym, hCcov, rfl⟩
  rw [PaperLib.UniformHypergraph.turanSystemDensity_def]
  refine csSup_le ⟨_, r, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
  rintro _ ⟨n, hrn, rfl⟩
  let μn : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ μ
  let μr : Measure (Fin r → X) := Measure.pi fun _ : Fin r ↦ μ
  let E : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard r
  let A : ↥E → Set (Fin n → X) := fun e ↦
    (fun z : Fin n → X ↦ z ∘ (e.1.orderEmbOfFin (Finset.mem_powersetCard.mp e.2).2)) ⁻¹' C
  have hset_meas : ∀ e : ↥E, MeasurableSet (A e) := fun e ↦
    hCmeas.preimage
      (measurePreserving_comp_inj μ
        (e.1.orderEmbOfFin (Finset.mem_powersetCard.mp e.2).2).injective).measurable
  have hT_le_y : ∀ y : Fin n → X,
      (PaperLib.UniformHypergraph.turanSystemNumber k r n : ℝ≥0∞) ≤
        (#(inducedTuranHypergraph C y).edges : ℝ≥0∞) :=
    fun y ↦ Nat.cast_le.mpr
      (PaperLib.UniformHypergraph.turanSystemNumber_le_card_edges
        (isTuranSystem_inducedTuranHypergraph hCcov y))
  have hT_le_enn :
      (PaperLib.UniformHypergraph.turanSystemNumber k r n : ℝ≥0∞) ≤
        (n.choose r : ℝ≥0∞) * μr C := by
    calc (PaperLib.UniformHypergraph.turanSystemNumber k r n : ℝ≥0∞)
        = ∫⁻ _y : Fin n → X,
            (PaperLib.UniformHypergraph.turanSystemNumber k r n : ℝ≥0∞) ∂μn := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ y : Fin n → X, (#(inducedTuranHypergraph C y).edges : ℝ≥0∞) ∂μn :=
          lintegral_mono hT_le_y
      _ = ∑ e ∈ E.attach, μn (A e) := by
          simp_rw [card_edges_inducedTuranHypergraph_eq_sum hCsym]
          rw [lintegral_finsetSum E.attach fun e _ ↦ measurable_const.indicator (hset_meas e)]
          exact Finset.sum_congr rfl fun e _ ↦ lintegral_indicator_one (hset_meas e)
      _ = ∑ _e ∈ E.attach, μr C := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          exact (measurePreserving_comp_inj μ
            (e.1.orderEmbOfFin (Finset.mem_powersetCard.mp e.2).2).injective).measure_preimage
              hCmeas.nullMeasurableSet
      _ = (n.choose r : ℝ≥0∞) * μr C := by
          rw [Finset.sum_const, Finset.card_attach, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
  have hne_top : (n.choose r : ℝ≥0∞) * μr C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
  have htoReal := ENNReal.toReal_mono hne_top hT_le_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at htoReal
  have hch_pos : (0 : ℝ) < (n.choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos (Set.mem_Ici.mp hrn)
  rw [div_le_iff₀ hch_pos, mul_comm]
  simpa only [measureReal_def] using htoReal

/-- For all positive integers `r < k`, the Turán system density equals the symmetric analytic
covering density over `[0, 1]`: `t(k, r) = s^\star([0, 1], k, r)`. -/
theorem turanSystemDensity_eq_symmAnalyticCoveringDensity {k r : ℕ} (hr : 0 < r) (hrk : r < k) :
    PaperLib.UniformHypergraph.turanSystemDensity k r =
      symmAnalyticCoveringDensity unitIntervalMeasure k r :=
  le_antisymm
    (turanSystemDensity_le_symmAnalyticCoveringDensity unitIntervalMeasure hrk.le)
    (symmAnalyticCoveringDensity_le_turanSystemDensity hr hrk.le)

/-- For all positive integers `r < k`, the optimal covering insertion code density is at most the
Turán system density: `s(k, r) ≤ t(k, r)`. -/
theorem coveringDensity_le_turanSystemDensity {k r : ℕ} (hr : 0 < r) (hrk : r < k) :
    coveringDensity k r ≤ PaperLib.UniformHypergraph.turanSystemDensity k r := by
  calc coveringDensity k r
      = analyticCoveringDensity unitIntervalMeasure k r :=
        coveringDensity_eq_analyticCoveringDensity hr hrk
    _ ≤ symmAnalyticCoveringDensity unitIntervalMeasure k r :=
        analyticCoveringDensity_le_symmAnalyticCoveringDensity unitIntervalMeasure hrk.le
    _ = PaperLib.UniformHypergraph.turanSystemDensity k r :=
        (turanSystemDensity_eq_symmAnalyticCoveringDensity hr hrk).symm

/-! ### 3. Asymptotic single-insertion upper bounds -/

/-- For every `1 ≤ r`, the optimal single-insertion covering density satisfies
`s(r + 1, r) ≤ 4.911 / (r + 1)`. -/
theorem coveringDensity_succ_le_four_nine_one_one_div {r : ℕ} (hr : 1 ≤ r) :
    coveringDensity (r + 1) r ≤ (4.911 : ℝ) / ((r : ℝ) + 1) :=
  (coveringDensity_le_turanSystemDensity hr (Nat.lt_succ_self r)).trans
    (TauCeti.UniformHypergraph.turanSystemDensity_succ_le_4911 hr)

/-- Eventually as `r → ∞`, the optimal single-insertion covering density satisfies
`s(r + 1, r) ≤ 4.911 / (r + 1)`. -/
theorem eventually_coveringDensity_succ_le_four_nine_one_one_div :
    ∀ᶠ r : ℕ in atTop, coveringDensity (r + 1) r ≤ (4.911 : ℝ) / ((r : ℝ) + 1) :=
  Filter.eventually_atTop.mpr ⟨1, fun _ hr ↦ coveringDensity_succ_le_four_nine_one_one_div hr⟩

/-- For every `1 ≤ r`, the optimal single-insertion covering density satisfies
`s(r + 1, r) ≤ 6.239 / (r + 1)`. -/
theorem coveringDensity_succ_le_six_two_three_nine_div {r : ℕ} (hr : 1 ≤ r) :
    coveringDensity (r + 1) r ≤ (6.239 : ℝ) / ((r : ℝ) + 1) :=
  (coveringDensity_le_turanSystemDensity hr (Nat.lt_succ_self r)).trans
    (TauCeti.UniformHypergraph.turanSystemDensity_succ_le_6239 hr)

/-- For every `1 ≤ r`, the optimal single-insertion covering density satisfies
`s(r + 1, r) ≤ 7 / (r + 1)`. -/
theorem coveringDensity_succ_le_seven_div {r : ℕ} (hr : 1 ≤ r) :
    coveringDensity (r + 1) r ≤ (7 : ℝ) / ((r : ℝ) + 1) :=
  (coveringDensity_succ_le_six_two_three_nine_div hr).trans (by gcongr; norm_num)

/-! ### 4. Concrete small-`r` codes and bounds (`r = 2` and `r = 3`) -/

/-- The symmetric single-insertion covering code `[0, 1/2]^2 ∪ (1/2, 1]^2` inside `[0, 1]^2`. -/
def binaryPartitionCode : Set (Fin 2 → Set.Icc (0 : ℝ) 1) :=
  {x | (∀ i, (x i : ℝ) ≤ 1 / 2) ∨ (∀ i, 1 / 2 < (x i : ℝ))}

theorem binaryPartitionCode_def :
    binaryPartitionCode = {x | (∀ i, (x i : ℝ) ≤ 1 / 2) ∨ (∀ i, 1 / 2 < (x i : ℝ))} := rfl

@[simp, grind =]
theorem mem_binaryPartitionCode_iff {x : Fin 2 → Set.Icc (0 : ℝ) 1} :
    x ∈ binaryPartitionCode ↔ (∀ i, (x i : ℝ) ≤ 1 / 2) ∨ (∀ i, 1 / 2 < (x i : ℝ)) := Iff.rfl

private lemma binaryPartitionCode_eq_union_pi :
    binaryPartitionCode =
      (Set.univ.pi fun _ : Fin 2 ↦ {t : Set.Icc (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 2}) ∪
        (Set.univ.pi fun _ : Fin 2 ↦ {t : Set.Icc (0 : ℝ) 1 | 1 / 2 < (t : ℝ)}) := by
  ext x
  simp [mem_binaryPartitionCode_iff]

/-- `binaryPartitionCode` is a Borel-measurable subset of `[0, 1]^2`. -/
theorem measurableSet_binaryPartitionCode : MeasurableSet binaryPartitionCode := by
  rw [binaryPartitionCode_eq_union_pi]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic.preimage measurable_subtype_coe).union
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi.preimage measurable_subtype_coe)

/-- `binaryPartitionCode` is symmetric under coordinate permutations of `Fin 2`. -/
theorem isSymmetric_binaryPartitionCode : IsSymmetric binaryPartitionCode := by
  rw [isSymmetric_iff]
  intro σ x hx
  rw [mem_binaryPartitionCode_iff] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl fun i ↦ hx (σ i)
  · exact Or.inr fun i ↦ hx (σ i)

/-- `binaryPartitionCode` covers `[0, 1]^3` as a single-insertion covering code. -/
theorem isCoveringCode_binaryPartitionCode : IsCoveringCode 3 2 binaryPartitionCode := by
  rw [isCoveringCode_iff]
  intro a
  have hcover_pair : ∀ (j : Fin 3),
      a ∘ j.succAbove ∈ binaryPartitionCode → ∃ x ∈ binaryPartitionCode, Covers x a :=
    fun j hj ↦ ⟨a ∘ j.succAbove, hj, (covers_succ_iff _ _).mpr ⟨j, rfl⟩⟩
  rcases le_or_gt (a 0 : ℝ) (1 / 2) with h0 | h0 <;>
    rcases le_or_gt (a 1 : ℝ) (1 / 2) with h1 | h1 <;>
    rcases le_or_gt (a 2 : ℝ) (1 / 2) with h2 | h2
  · exact hcover_pair 2 (mem_binaryPartitionCode_iff.mpr (Or.inl fun i ↦ by
      fin_cases i <;> [exact h0; exact h1]))
  · exact hcover_pair 2 (mem_binaryPartitionCode_iff.mpr (Or.inl fun i ↦ by
      fin_cases i <;> [exact h0; exact h1]))
  · exact hcover_pair 1 (mem_binaryPartitionCode_iff.mpr (Or.inl fun i ↦ by
      fin_cases i <;> [exact h0; exact h2]))
  · exact hcover_pair 0 (mem_binaryPartitionCode_iff.mpr (Or.inr fun i ↦ by
      fin_cases i <;> [exact h1; exact h2]))
  · exact hcover_pair 0 (mem_binaryPartitionCode_iff.mpr (Or.inl fun i ↦ by
      fin_cases i <;> [exact h1; exact h2]))
  · exact hcover_pair 1 (mem_binaryPartitionCode_iff.mpr (Or.inr fun i ↦ by
      fin_cases i <;> [exact h0; exact h2]))
  · exact hcover_pair 2 (mem_binaryPartitionCode_iff.mpr (Or.inr fun i ↦ by
      fin_cases i <;> [exact h0; exact h1]))
  · exact hcover_pair 2 (mem_binaryPartitionCode_iff.mpr (Or.inr fun i ↦ by
      fin_cases i <;> [exact h0; exact h1]))

/-- `binaryPartitionCode` has product Lebesgue measure `1 / 2` on `[0, 1]^2`. -/
theorem measureReal_binaryPartitionCode :
    (Measure.pi fun _ : Fin 2 ↦ unitIntervalMeasure).real binaryPartitionCode = 1 / 2 := by
  let A₀ : Set (Set.Icc (0 : ℝ) 1) := {t | (t : ℝ) ≤ 1 / 2}
  let A₁ : Set (Set.Icc (0 : ℝ) 1) := {t | 1 / 2 < (t : ℝ)}
  have hA₀_img : Subtype.val '' A₀ = Set.Icc (0 : ℝ) (1 / 2) := by
    ext r
    simp only [A₀, Set.mem_image, Subtype.exists, Set.mem_Icc, Set.mem_ofPred_eq]
    exact ⟨fun ⟨t, ht, hle, hEq⟩ ↦ ⟨hEq ▸ ht.1, hEq ▸ hle⟩,
      fun ⟨h0, hhalf⟩ ↦ ⟨r, ⟨h0, hhalf.trans (by norm_num)⟩, hhalf, rfl⟩⟩
  have hA₁_img : Subtype.val '' A₁ = Set.Ioc (1 / 2 : ℝ) 1 := by
    ext r
    simp only [A₁, Set.mem_image, Subtype.exists, Set.mem_Icc, Set.mem_Ioc, Set.mem_ofPred_eq]
    exact ⟨fun ⟨t, ht, hgt, hEq⟩ ↦ ⟨hEq ▸ hgt, hEq ▸ ht.2⟩,
      fun ⟨hhalf, h1⟩ ↦ ⟨r, ⟨le_trans (by norm_num) hhalf.le, h1⟩, hhalf, rfl⟩⟩
  have hμ₀ : unitIntervalMeasure A₀ = ENNReal.ofReal (1 / 2) := by
    rw [unitIntervalMeasure_apply, hA₀_img, Real.volume_Icc, sub_zero]
  have hμ₁ : unitIntervalMeasure A₁ = ENNReal.ofReal (1 / 2) := by
    rw [unitIntervalMeasure_apply, hA₁_img, Real.volume_Ioc]
    norm_num
  have hdisj : Disjoint (Set.univ.pi fun _ : Fin 2 ↦ A₀) (Set.univ.pi fun _ : Fin 2 ↦ A₁) :=
    Set.disjoint_left.mpr fun x hx0 hx1 ↦ by
      have h0le : (x 0 : ℝ) ≤ 1 / 2 := hx0 0 (Set.mem_univ 0)
      have h0gt : 1 / 2 < (x 0 : ℝ) := hx1 0 (Set.mem_univ 0)
      exact not_lt_of_ge h0le h0gt
  have hmeas₁ : MeasurableSet (Set.univ.pi fun _ : Fin 2 ↦ A₁) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi.preimage measurable_subtype_coe
  have hmeas_code :
      (Measure.pi fun _ : Fin 2 ↦ unitIntervalMeasure) binaryPartitionCode =
        ENNReal.ofReal (1 / 2) ^ 2 + ENNReal.ofReal (1 / 2) ^ 2 := by
    rw [binaryPartitionCode_eq_union_pi]
    change (Measure.pi fun _ : Fin 2 ↦ unitIntervalMeasure)
        ((Set.univ.pi fun _ : Fin 2 ↦ A₀) ∪ (Set.univ.pi fun _ : Fin 2 ↦ A₁)) = _
    rw [measure_union hdisj hmeas₁, Measure.pi_pi, Measure.pi_pi]
    simp [hμ₀, hμ₁]
  have hne : ENNReal.ofReal (1 / 2) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [measureReal_def, hmeas_code, ENNReal.toReal_add hne hne, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- Direct upper bound `s^\star([0, 1], 3, 2) ≤ 1 / 2` witnessed by `binaryPartitionCode`. -/
theorem symmAnalyticCoveringDensity_three_two_le :
    symmAnalyticCoveringDensity unitIntervalMeasure 3 2 ≤ 1 / 2 :=
  (symmAnalyticCoveringDensity_le_measureReal unitIntervalMeasure
    measurableSet_binaryPartitionCode.nullMeasurableSet
    isSymmetric_binaryPartitionCode isCoveringCode_binaryPartitionCode).trans_eq
    measureReal_binaryPartitionCode

/-- Exact value of the symmetric analytic single-insertion covering density at `r = 2`:
`s^\star([0, 1], 3, 2) = 1 / 2`. -/
theorem symmAnalyticCoveringDensity_three_two :
    symmAnalyticCoveringDensity unitIntervalMeasure 3 2 = 1 / 2 := by
  rw [← turanSystemDensity_eq_symmAnalyticCoveringDensity (by omega) (by omega),
    TauCeti.UniformHypergraph.turanSystemDensity_two_three]

/-- Upper bound `s(3, 2) ≤ 1 / 2` on the single-insertion covering density at `r = 2`. -/
theorem coveringDensity_three_two_le : coveringDensity 3 2 ≤ 1 / 2 :=
  (coveringDensity_le_turanSystemDensity (by omega) (by omega)).trans_eq
    TauCeti.UniformHypergraph.turanSystemDensity_two_three

/-- Upper bound `s(4, 3) ≤ 4 / 9` on the single-insertion covering density at `r = 3`. -/
theorem coveringDensity_four_three_le : coveringDensity 4 3 ≤ 4 / 9 :=
  (coveringDensity_le_turanSystemDensity (by omega) (by omega)).trans
    TauCeti.UniformHypergraph.turanSystemDensity_three_four_le

end Papers.arxiv_2409_06425
