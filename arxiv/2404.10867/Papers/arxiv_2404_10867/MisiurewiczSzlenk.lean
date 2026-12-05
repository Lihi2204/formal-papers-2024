module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Calderón, E. Villar-Sepúlveda,
   "Unifying topological entropy notions for piecewise continuous maps on the interval",
   arXiv:2404.10867, https://arxiv.org/abs/2404.10867. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10867.CondEntropy

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Misiurewicz--Szlenk Formula and Zero Entropy for Injective Pc-Maps

Formalization of `Theorem \ref{HTOP.LEQ}` (`main.tex:1162-1167`), `Theorem \ref{main2}`
(`main.tex:187-193`), and `Corollary \ref{GIORNO-GIOVANNA}` / `Corollary \ref{COSA}`
(`main.tex:195-199, 1180-1200`) of *Unifying topological entropy notions for piecewise continuous
maps on the interval* (`arXiv:2404.10867`).

## Main declarations

- `Papers.arxiv_2404_10867.IsPiecewiseStrictMono.pcEntropy_eq_pcCoverEntropy_naturalCover`:
  for piecewise strictly monotone `f`, `pcEntropy f Set.univ` equals
  `pcCoverEntropy f Set.univ f.naturalCover` (`\eqref{INQ.FIN}`, `main.tex:1170-1172`).
- `Papers.arxiv_2404_10867.pcEntropy_lt_top`: finiteness `pcEntropy f Set.univ < ⊤` for every
  `PcMap`.
- `Papers.arxiv_2404_10867.pcEntropy_le_lapEntropy`,
  `Papers.arxiv_2404_10867.pcEntropy_eq_lapEntropy`: `Theorem \ref{main2}` (`main.tex:187-193`,
  Misiurewicz--Szlenk formula $h_{\mathrm{top}}(f) = \lim_{n \to \infty} \frac{1}{n} \log c_n$).
- `Papers.arxiv_2404_10867.IsPiecewiseStrictMono.pcEntropy_eq_lapEntropy`:
  `Theorem \ref{HTOP.LEQ}` (`main.tex:1162-1167`).
- `Papers.arxiv_2404_10867.IsPiecewiseInjective`: injectivity over the union of continuity
  pieces (`main.tex:195`).
- `Papers.arxiv_2404_10867.IsPiecewiseInjective.monotonePieceCount_iterate_le`,
  `Papers.arxiv_2404_10867.IsPiecewiseInjective.pcEntropy_eq_zero`:
  `Corollary \ref{GIORNO-GIOVANNA}` / `Corollary \ref{COSA}` (`main.tex:197-199, 1181-1200`).

## Source correspondence

- `main.tex:187-193`: `pcEntropy_eq_lapEntropy`,
  `tendsto_log_monotonePieceCount_div`.
- `main.tex:1162-1178`:
  `IsPiecewiseStrictMono.pcEntropy_eq_pcCoverEntropy_naturalCover`,
  `IsPiecewiseStrictMono.pcEntropy_eq_lapEntropy`.
- `main.tex:195-199, 1180-1200`:
  `IsPiecewiseInjective`, `IsPiecewiseInjective.monotonePieceCount_iterate_le`,
  `IsPiecewiseInjective.pcEntropy_eq_zero`.

## Formalization Notes

In `main.tex:1175` (`Theorem \ref{HTOP.LEQ}`), the proof invokes $c_n = \#(\mathcal{D}^n)$ from
`main.tex:1046`; in `main.tex:1191` (`Corollary \ref{COSA}`), the proof argues via the number of
continuity pieces of $f^k$. Here we prove the full equality `main2` for every `PcMap` directly by
building a piecewise strictly monotone surrogate `g_m` on each minimal monotonicity partition in
$\Phi(f^m)$, and prove `COSA` rigorously by bounding $\#(\Delta_f^n) \le n(N - 1)$ via injectivity.
-/

public section

namespace Papers.arxiv_2404_10867

open Filter Function Set Topology
open scoped Topology

section NaturalCoverEquality

/-- For every piecewise strictly monotone `PcMap` `f`, `pcEntropy f Set.univ` equals the cover
entropy of its natural cover (`main.tex:1170-1172`). -/
theorem IsPiecewiseStrictMono.pcEntropy_eq_pcCoverEntropy_naturalCover {a b : ℝ} {hab : a < b}
    {f : PcMap hab} (hf : IsPiecewiseStrictMono f) :
    pcEntropy f Set.univ = ((pcCoverEntropy f Set.univ f.naturalCover : ℝ) : EReal) := by
  have hnat_one := (subcoverMincard_pcDynCover_naturalCover f le_rfl).1
  rw [Set.univ_inter, pcDynCover_one, f.pcSdiff_naturalCover_boundarySet] at hnat_one
  have hnat_fin : Dynamics.subcoverMincard f.regularPoints f.naturalCover < ⊤ :=
    hnat_one ▸ WithTop.coe_lt_top _
  refine le_antisymm ?_ hf.pcCoverEntropy_naturalCover_le_pcEntropy
  calc
    pcEntropy f Set.univ ≤
        ((pcCoverEntropy f Set.univ f.naturalCover : ℝ) : EReal) +
          pcCondEntropy f f.naturalCover :=
      pcEntropy_le_add_pcCondEntropy f hnat_fin
    _ = ((pcCoverEntropy f Set.univ f.naturalCover : ℝ) : EReal) := by
      rw [pcCondEntropy_naturalCover_eq_zero hf, add_zero]

/-- Every `PcMap` has finite topological entropy `pcEntropy f Set.univ < ⊤`. -/
theorem pcEntropy_lt_top {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    pcEntropy f Set.univ < ⊤ := by
  rw [← pcEntropy_critRefinement f,
    f.isPiecewiseStrictMono_critRefinement.pcEntropy_eq_pcCoverEntropy_naturalCover]
  exact EReal.coe_lt_top _

end NaturalCoverEquality

section MisiurewiczSzlenkUpperBound

private noncomputable def midIcc {a b : ℝ} (x y : Set.Icc a b) : Set.Icc a b :=
  ⟨((x : ℝ) + y) / 2, ⟨by linarith [x.2.1, y.2.1], by linarith [x.2.2, y.2.2]⟩⟩

private lemma lt_midIcc {a b : ℝ} {x y : Set.Icc a b} (hxy : x < y) : x < midIcc x y :=
  Subtype.coe_lt_coe.mp (by dsimp [midIcc]; linarith [Subtype.coe_lt_coe.mpr hxy])

private lemma midIcc_lt {a b : ℝ} {x y : Set.Icc a b} (hxy : x < y) : midIcc x y < y :=
  Subtype.coe_lt_coe.mp (by dsimp [midIcc]; linarith [Subtype.coe_lt_coe.mpr hxy])

private def subdivCell {a b : ℝ} {M : ℕ} (s : Fin (M + 1) → Set.Icc a b) (i : Fin M) :
    Set (Set.Icc a b) :=
  {x | (i.1 = 0 ∨ s i.castSucc < x) ∧ (i.1 + 1 = M ∨ x < s i.succ)}

private lemma isOpen_subdivCell {a b : ℝ} {M : ℕ} (s : Fin (M + 1) → Set.Icc a b) (i : Fin M) :
    IsOpen (subdivCell s i) := by
  have h1 : IsOpen {x : Set.Icc a b | i.1 = 0 ∨ s i.castSucc < x} := by
    by_cases h : i.1 = 0 <;> [simp [h]; (simp only [h, false_or]; exact isOpen_Ioi)]
  have h2 : IsOpen {x : Set.Icc a b | i.1 + 1 = M ∨ x < s i.succ} := by
    by_cases h : i.1 + 1 = M <;> [simp [h]; (simp only [h, false_or]; exact isOpen_Iio)]
  exact h1.inter h2

private lemma lt_of_mem_subdivCell_of_lt {a b : ℝ} {hab : a < b} {M : ℕ}
    {s : Fin (M + 1) → Set.Icc a b} (hs : Order.IsStrictIntervalSubdivision s
      (PcMap.leftEnd (hab := hab)) (PcMap.rightEnd (hab := hab))) {i j : Fin M} (hij : i < j)
    {x y : Set.Icc a b} (hx : x ∈ subdivCell s i) (hy : y ∈ subdivCell s j) : x < y := by
  rw [Fin.lt_def] at hij
  have hiM : i.1 + 1 ≠ M := by have := j.isLt; omega
  have hj0 : j.1 ≠ 0 := by omega
  exact ((hx.2.resolve_left hiM).trans_le (hs.isIntervalSubdivision.monotone
    (Fin.le_iff_val_le_val.mpr (by simpa using hij)))).trans (hy.1.resolve_left hj0)

private lemma closure_subdivCell {a b : ℝ} {hab : a < b} {M : ℕ}
    {s : Fin (M + 1) → Set.Icc a b} (hs : Order.IsStrictIntervalSubdivision s
      (PcMap.leftEnd (hab := hab)) (PcMap.rightEnd (hab := hab))) (i : Fin M) :
    closure (subdivCell s i) = Set.Icc (s i.castSucc) (s i.succ) := by
  have hsub : subdivCell s i ⊆ Set.Icc (s i.castSucc) (s i.succ) := fun x hx ↦
    ⟨hx.1.elim (fun h0 ↦ (Fin.ext h0 : i.castSucc = 0) ▸
        hs.isIntervalSubdivision.apply_zero.symm ▸ PcMap.leftEnd_le x) le_of_lt,
     hx.2.elim (fun hM ↦ (Fin.ext hM : i.succ = Fin.last M) ▸
        hs.isIntervalSubdivision.apply_last.symm ▸ PcMap.le_rightEnd x) le_of_lt⟩
  refine Set.Subset.antisymm (isClosed_Icc.closure_subset_iff.mpr hsub) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hlt := Subtype.coe_lt_coe.mpr (hs.apply_castSucc_lt_succ i)
  have hx1 : (s i.castSucc : ℝ) ≤ x := hx.1
  have hx2 : (x : ℝ) ≤ s i.succ := hx.2
  let lo := max (s i.castSucc : ℝ) ((x : ℝ) - ε / 2)
  let hi := min (s i.succ : ℝ) ((x : ℝ) + ε / 2)
  have hlohi : lo < hi := lt_min (max_lt hlt (by linarith)) (max_lt (by linarith) (by linarith))
  let mVal := (lo + hi) / 2
  have hm_lo : lo < mVal := by dsimp [mVal]; linarith
  have hm_hi : mVal < hi := by dsimp [mVal]; linarith
  let y : Set.Icc a b := ⟨mVal, ⟨(s i.castSucc).2.1.trans ((le_max_left _ _).trans hm_lo.le),
    (hm_hi.le.trans (min_le_left _ _)).trans (s i.succ).2.2⟩⟩
  refine ⟨y, ⟨Or.inr (Subtype.coe_lt_coe.mp ((le_max_left _ _).trans_lt hm_lo)),
    Or.inr (Subtype.coe_lt_coe.mp (hm_hi.trans_le (min_le_left _ _)))⟩, ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq]
  have hy1 : (x : ℝ) - ε / 2 < (y : ℝ) := (le_max_right _ _).trans_lt hm_lo
  have hy2 : (y : ℝ) < (x : ℝ) + ε / 2 := hm_hi.trans_le (min_le_right _ _)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma dense_compl_of_countable {a b : ℝ} (hab : a < b) {S : Set (Set.Icc a b)}
    (hS : Sᶜ.Countable) : Dense S := by
  rw [dense_iff_inter_open]
  intro U hUo ⟨x, hxU⟩
  rcases Metric.isOpen_iff.mp hUo x hxU with ⟨ε, hε, hball⟩
  by_contra hne
  have hsub : ∀ z ∈ U, z ∈ Sᶜ := fun z hz hmem ↦ hne ⟨z, hz, hmem⟩
  obtain ⟨u, v, huv, hIoo⟩ : ∃ u v : ℝ, u < v ∧
      ∀ t ∈ Set.Ioo u v, ∃ ht : t ∈ Set.Icc a b, (⟨t, ht⟩ : Set.Icc a b) ∈ U := by
    by_cases hax : a < (x : ℝ)
    · refine ⟨max a ((x : ℝ) - ε / 2), (x : ℝ), max_lt hax (by linarith), fun t ht ↦ ?_⟩
      have htIcc : t ∈ Set.Icc a b := ⟨(le_max_left _ _).trans ht.1.le, ht.2.le.trans x.2.2⟩
      refine ⟨htIcc, hball ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have h1 : (x : ℝ) - ε / 2 < t := (le_max_right _ _).trans_lt ht.1
      exact abs_lt.mpr ⟨by linarith, by linarith [ht.2]⟩
    · have hxa : (x : ℝ) = a := le_antisymm (le_of_not_gt hax) x.2.1
      refine ⟨a, min b (a + ε / 2), lt_min hab (by linarith), fun t ht ↦ ?_⟩
      have htIcc : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
      refine ⟨htIcc, hball ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hxa]
      have h2 : t < a + ε / 2 := ht.2.trans_le (min_le_right _ _)
      exact abs_lt.mpr ⟨by linarith [ht.1], by linarith⟩
  have hcount : (Set.Ioo u v).Countable := by
    let φ : Set.Ioo u v → ↥Sᶜ := fun t ↦ ⟨⟨t.1, (hIoo t.1 t.2).1⟩, hsub _ (hIoo t.1 t.2).2⟩
    have hφinj : Function.Injective φ := fun _ _ hst ↦
      Subtype.ext (congrArg (fun p : ↥Sᶜ ↦ (p.1 : ℝ)) hst)
    have : Countable ↥Sᶜ := Set.countable_coe_iff.mp hS
    exact Set.countable_coe_iff.mpr hφinj.countable
  have hle : Cardinal.mk (Set.Ioo u v) ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr hcount
  rw [Cardinal.mk_Ioo_real huv] at hle
  exact (Cardinal.aleph0_lt_continuum.trans_le hle).false

private lemma nhdsNE_neBot_Icc {a b : ℝ} (hab : a < b) (x : Set.Icc a b) : (𝓝[≠] x).NeBot := by
  rcases eq_or_lt_of_le (PcMap.leftEnd_le (hab := hab) x) with hax | hax
  · have hxr : x < PcMap.rightEnd (hab := hab) :=
      hax ▸ PcMap.leftEnd_lt_rightEnd (hab := hab)
    exact (nhdsGT_neBot_of_lt hxr).mono (nhdsWithin_mono x fun _ h ↦ ne_of_gt h)
  · exact (nhdsLT_neBot_of_lt hax).mono (nhdsWithin_mono x fun _ h ↦ ne_of_lt h)

private lemma mem_regularPoints_to_iterate {a b : ℝ} {hab : a < b} (f : PcMap hab) (m : ℕ) :
    f.regularPoints ⊆ regularPointsOf (f^[m]) (f.iterBoundarySet m) := by
  intro x hx
  rw [mem_regularPointsOf_iff]
  intro k hbd
  rw [← Function.iterate_mul] at hbd
  rcases f.mem_iterBoundarySet_iff.mp hbd with ⟨j, _, hj⟩
  rw [← Function.iterate_add_apply] at hj
  exact f.mem_regularPoints_iff.mp hx (j + m * k) hj

private lemma relOpenCover_ball_Icc {a b : ℝ} {hab : a < b} {δ : ℝ} (hδ : 0 < δ) :
    IsRelOpenCover (Set.univ : Set (Set.Icc a b)) Set.univ
      (Set.range (fun z : Set.Icc a b ↦ Metric.ball z δ)) := by
  rw [isRelOpenCover_univ_iff, isPcCover_iff, isCollection_iff]
  refine ⟨⟨?_, ?_, fun x _ ↦ ?_⟩, ?_⟩
  · rintro ⟨z, hz⟩
    exact Set.notMem_empty z (hz ▸ Metric.mem_ball_self hδ)
  · exact ⟨Metric.ball (PcMap.leftEnd (hab := hab)) δ, PcMap.leftEnd (hab := hab), rfl⟩
  · exact Set.mem_sUnion.mpr ⟨Metric.ball x δ, ⟨x, rfl⟩, Metric.mem_ball_self hδ⟩
  · rintro _ ⟨z, rfl⟩
    exact Metric.isOpen_ball

private lemma mem_pcDynCover_iff_of_pos'' {α : Type*} {g : α → α} {Δ : Set α}
    {𝒞 : Set (Set α)} {n : ℕ} (hn : 1 ≤ n) {E : Set α} :
    E ∈ pcDynCover g Δ 𝒞 n ↔
      E.Nonempty ∧
        ∃ C : Fin n → Set α, (∀ j, C j ∈ 𝒞) ∧ E = ⋂ j : Fin n, (g^[j.1]) ⁻¹' (C j \ Δ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [pcDynCover_succ_eq_pcBigJoin, mem_pcBigJoin_iff]
  constructor
  · rintro ⟨hne, B, hB, rfl⟩
    choose D hD hDeq using fun j ↦ (mem_pcPreimage_iff.mp (hB j)).2
    choose C hC hCeq using fun j ↦ (mem_pcSdiff_iff.mp (hD j)).2
    refine ⟨hne, C, hC, ?_⟩
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_sdiff]
    refine forall_congr' fun j ↦ ?_
    rw [← hDeq j, ← hCeq j]
    rfl
  · rintro ⟨hne, C, hC, rfl⟩
    refine ⟨hne, fun j ↦ (g^[j.1]) ⁻¹' (C j \ Δ), fun j ↦ ?_, rfl⟩
    obtain ⟨x, hx⟩ := hne.mono (Set.iInter_subset _ j)
    exact mem_pcPreimage_iff.mpr ⟨⟨x, hx⟩, C j \ Δ,
      mem_pcSdiff_iff.mpr ⟨⟨g^[j.1] x, hx⟩, C j, hC j, rfl⟩, rfl⟩

private lemma entropyOf_iterate_le_pcEntropy_of_eq_off {a b : ℝ} {hab : a < b}
    (f g : PcMap hab) {m : ℕ} (hm : 1 ≤ m)
    (heq : ∀ x : Set.Icc a b, x ∉ f.iterBoundarySet m → x ∉ g.boundarySet → g x = f^[m] x) :
    entropyOf (f^[m]) (f.iterBoundarySet m) Set.univ ≤ pcEntropy g Set.univ := by
  classical
  let T : Set.Icc a b → Set.Icc a b := f^[m]
  let Δ₁ : Set (Set.Icc a b) := f.iterBoundarySet m
  let B : Set (Set.Icc a b) := Δ₁ ∪ g.boundarySet
  have hBfin : B.Finite := (f.finite_iterBoundarySet m).union g.finite_boundarySet
  let R : Set (Set.Icc a b) := regularPointsOf g B
  have hR_count : Rᶜ.Countable := by
    have hcomp : Rᶜ = ⋃ k : ℕ, (g^[k]) ⁻¹' B := by
      ext x
      simp only [R, Set.mem_compl_iff, mem_regularPointsOf_iff, not_forall, not_not,
        Set.mem_iUnion, Set.mem_preimage]
    rw [hcomp]
    exact Set.countable_iUnion fun k ↦ (g.finite_preimage_iterate_set hBfin k).countable
  have hR_dense : Dense R := dense_compl_of_countable hab hR_count
  have hR_reg : R ⊆ g.regularPoints := fun x hx ↦ by
    rw [g.mem_regularPoints_iff]
    intro k hbd
    exact mem_regularPointsOf_iff.mp hx k (Or.inr hbd)
  have hR_iter : ∀ x ∈ R, ∀ k : ℕ, g^[k] x = T^[k] x := fun x hx k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk : g^[k] x ∉ B := mem_regularPointsOf_iff.mp hx k
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
        heq _ (fun h ↦ hk (Or.inl h)) (fun h ↦ hk (Or.inr h))]
  have hTne : (Set.univ ∩ regularPointsOf T Δ₁).Nonempty := by
    obtain ⟨x, hx⟩ := f.nonempty_regularPoints
    exact ⟨x, Set.mem_univ x, mem_regularPoints_to_iterate f m hx⟩
  have hTmap : MapsTo T (Set.univ ∩ regularPointsOf T Δ₁) (Set.univ ∩ regularPointsOf T Δ₁) := by
    simpa using mapsTo_regularPointsOf T Δ₁
  have hgne : (Set.univ ∩ regularPointsOf g g.boundarySet).Nonempty := by
    simpa [g.regularPoints_eq] using g.nonempty_regularPoints
  have hgmap : MapsTo g (Set.univ ∩ regularPointsOf g g.boundarySet)
      (Set.univ ∩ regularPointsOf g g.boundarySet) := by
    simpa using mapsTo_regularPointsOf g g.boundarySet
  rw [entropyOf_def]
  refine iSup₂_le fun 𝒰 h𝒰 ↦ ?_
  obtain ⟨δ, hδ, hleb⟩ := exists_lebesgue_number_relOpenCover isCompact_univ h𝒰
  let ℬ : Set (Set (Set.Icc a b)) := Set.range (fun z : Set.Icc a b ↦ Metric.ball z (δ / 3))
  have hℬ : IsRelOpenCover Set.univ Set.univ ℬ :=
    relOpenCover_ball_Icc (hab := hab) (by positivity : 0 < δ / 3)
  have h𝒰fin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf T Δ₁) 𝒰 < ⊤ :=
    (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left 𝒰).trans_lt
      (h𝒰.subcoverMincard_lt_top isCompact_univ)
  have hℬfin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet) ℬ < ⊤ :=
    (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left ℬ).trans_lt
      (hℬ.subcoverMincard_lt_top isCompact_univ)
  have hcard_le : ∀ n : ℕ, 1 ≤ n →
      Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf T Δ₁) (pcDynCover T Δ₁ 𝒰 n) ≤
        Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
          (pcDynCover g g.boundarySet ℬ n) := by
    intro n hn
    have hℬn : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
        (pcDynCover g g.boundarySet ℬ n) < ⊤ :=
      subcoverMincard_pcDynCover_lt_top_of_mapsTo (Δ := g.boundarySet)
        (mapsTo_univ g _) (hℬ.subcoverMincard_lt_top isCompact_univ) n
    obtain ⟨G, hGℬ, hGcov, hGcard⟩ := (Dynamics.subcoverMincard_finite_iff _ _).mp hℬn
    let G' : Finset (Set (Set.Icc a b)) := G.filter fun E ↦ (E ∩ R).Nonempty
    have hG'cov : R ⊆ ⋃ E ∈ G', E ∩ R := fun x hxR ↦ by
      have hx' : x ∈ Set.univ ∩ regularPointsOf g g.boundarySet :=
        ⟨Set.mem_univ x, g.regularPoints_eq ▸ hR_reg hxR⟩
      obtain ⟨E, hEG, hxE⟩ := Set.mem_iUnion₂.mp (hGcov hx')
      exact Set.mem_iUnion₂.mpr ⟨E, Finset.mem_filter.mpr ⟨hEG, ⟨x, hxE, hxR⟩⟩, hxE, hxR⟩
    have hlift : ∀ E : G', ∃ F ∈ Dynamics.dynSetCover T 𝒰 n,
        ∀ x ∈ regularPointsOf T Δ₁, x ∈ closure (E.1 ∩ R) → x ∈ F := by
      rintro ⟨E, hEG'⟩
      have hEG : E ∈ G := (Finset.mem_filter.mp hEG').1
      rcases (mem_pcDynCover_iff_of_pos'' hn).mp (hGℬ hEG) with ⟨_, C, hCℬ, rfl⟩
      choose z hz_eq using fun j : Fin n ↦ hCℬ j
      choose U hU𝒰 hUsub using fun j : Fin n ↦ hleb (z j) (Set.mem_univ _)
      refine ⟨⋂ j : Fin n, (T^[j.1]) ⁻¹' U j, ?_, fun x hxreg hxclo ↦ ?_⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
        exact Dynamics.mem_dynSetCover_succ_iff.mpr ⟨U, hU𝒰, rfl⟩
      · refine Set.mem_iInter.mpr fun j ↦ ?_
        have hcont : ContinuousAt (T^[j.1]) x := by
          have hx_not : x ∉ f.iterBoundarySet (m * j.1) := fun hbd ↦ by
            rcases f.mem_iterBoundarySet_iff.mp hbd with ⟨r, hr, hrbd⟩
            let q := r / m
            let rem := r % m
            have hq : q < j.1 := Nat.div_lt_of_lt_mul hr
            have hrem : rem < m := Nat.mod_lt r hm
            have hsplit : r = rem + m * q := by
              change r = r % m + m * (r / m)
              rw [add_comm]
              exact (Nat.div_add_mod r m).symm
            have hfx_bd : f^[rem] (T^[q] x) ∈ f.boundarySet := by
              change f^[rem] ((f^[m])^[q] x) ∈ f.boundarySet
              rw [← Function.iterate_mul, ← Function.iterate_add_apply, ← hsplit]
              exact hrbd
            exact mem_regularPointsOf_iff.mp hxreg q
              (f.mem_iterBoundarySet_iff.mpr ⟨rem, hrem, hfx_bd⟩)
          change ContinuousAt ((f^[m])^[j.1]) x
          rw [← Function.iterate_mul]
          exact f.continuousAt_iterate_of_notMem_iterBoundarySet hx_not
        have hclo : T^[j.1] x ∈ Metric.closedBall (z j) (δ / 3) := by
          by_contra hnot
          have hnhds : (T^[j.1]) ⁻¹' (Metric.closedBall (z j) (δ / 3))ᶜ ∈ 𝓝 x :=
            hcont.preimage_mem_nhds (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot)
          obtain ⟨y, hy_not, hyE, hyR⟩ := mem_closure_iff_nhds.mp hxclo _ hnhds
          have hyj : g^[j.1] y ∈ C j := (Set.mem_iInter.mp hyE j).1
          rw [hR_iter y hyR j.1, ← hz_eq j] at hyj
          exact hy_not (Metric.ball_subset_closedBall hyj)
        exact hUsub j (Metric.closedBall_subset_ball (by linarith) hclo)
    choose φ hφ𝒰 hφclo using hlift
    let H : Finset (Set (Set.Icc a b)) := G'.attach.image φ
    have hHU : (H : Set (Set (Set.Icc a b))) ⊆ Dynamics.dynSetCover T 𝒰 n := by
      intro F hF
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hF) with ⟨E, _, rfl⟩
      exact hφ𝒰 E
    have hclosed_union : IsClosed (⋃ E ∈ G', closure (E ∩ R)) :=
      G'.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
    have hR_sub : R ⊆ ⋃ E ∈ G', closure (E ∩ R) := fun x hx ↦ by
      obtain ⟨E, hEG', hxER⟩ := Set.mem_iUnion₂.mp (hG'cov hx)
      exact Set.mem_iUnion₂.mpr ⟨E, hEG', subset_closure hxER⟩
    have huniv_sub : (Set.univ : Set (Set.Icc a b)) ⊆ ⋃ E ∈ G', closure (E ∩ R) := by
      simpa only [hR_dense.closure_eq] using hclosed_union.closure_subset_iff.mpr hR_sub
    have hHcov : Set.univ ∩ regularPointsOf T Δ₁ ⊆ ⋃ F ∈ H, F := by
      intro x ⟨hxU, hxreg⟩
      obtain ⟨E, hEG', hxclo⟩ := Set.mem_iUnion₂.mp (huniv_sub hxU)
      exact Set.mem_iUnion₂.mpr
        ⟨φ ⟨E, hEG'⟩, Finset.mem_image_of_mem φ (Finset.mem_attach G' ⟨E, hEG'⟩),
          hφclo ⟨E, hEG'⟩ x hxreg hxclo⟩
    rw [subcoverMincard_pcDynCover_eq_dynSetCover Set.inter_subset_right]
    refine (Dynamics.subcoverMincard_le_card hHU hHcov).trans ?_
    calc
      (H.card : ℕ∞) ≤ (G'.attach.card : ℕ∞) := WithTop.coe_le_coe.mpr Finset.card_image_le
      _ = (G'.card : ℕ∞) := by simp
      _ ≤ (G.card : ℕ∞) := WithTop.coe_le_coe.mpr (Finset.card_filter_le G _)
      _ = Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
            (pcDynCover g g.boundarySet ℬ n) := hGcard
  have hle_cov : coverEntropyOf T Δ₁ Set.univ 𝒰 ≤
      coverEntropyOf g g.boundarySet Set.univ ℬ := by
    refine le_of_tendsto_of_tendsto (tendsto_coverEntropyOf hTne hTmap h𝒰fin)
      (tendsto_coverEntropyOf hgne hgmap hℬfin) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have hℬn : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
        (pcDynCover g g.boundarySet ℬ n) < ⊤ :=
      subcoverMincard_pcDynCover_lt_top_of_mapsTo (Δ := g.boundarySet)
        (mapsTo_univ g _) (hℬ.subcoverMincard_lt_top isCompact_univ) n
    have h𝒰n : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf T Δ₁)
        (pcDynCover T Δ₁ 𝒰 n) < ⊤ := (hcard_le n hn).trans_lt hℬn
    have hpos : (0 : ℝ) < ((Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf T Δ₁)
        (pcDynCover T Δ₁ 𝒰 n)).toNat : ℝ) := by
      refine Nat.cast_pos.mpr (ENat.toNat_pos ?_ h𝒰n.ne)
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (Dynamics.one_le_subcoverMincard_iff.mpr hTne))
    exact Real.log_le_log hpos (Nat.cast_le.mpr (ENat.toNat_le_toNat (hcard_le n hn) hℬn.ne))
  rw [pcEntropy_def]
  exact (EReal.coe_le_coe_iff.mpr hle_cov).trans
    (coe_coverEntropyOf_le_entropyOf g g.boundarySet Set.univ hℬ)

private lemma pcEntropy_iterate_mul_le_log_monotonePieceCount {a b : ℝ} {hab : a < b}
    (f : PcMap hab) {m : ℕ} (hm : 1 ≤ m) :
    (m : EReal) * pcEntropy f Set.univ ≤
      ((Real.log (monotonePieceCount hab (f^[m]) : ℝ) : ℝ) : EReal) := by
  classical
  obtain ⟨hc_pos, partM, hpartM, hcard⟩ :=
    exists_isMonotonePartition_card_eq hab (monotonePartitions_iterate_nonempty f m)
  rw [mem_monotonePartitions_iff, isMonotonePartition_iff] at hpartM
  choose F hFcont hFmono hFlim using fun P : partM ↦ isMonoContExtOn_iff.mp (hpartM.2.2 P.1 P.2).2.2
  have hFstrict :
      ∀ P : partM, StrictMonoOn (F P) (interior P.1) ∨ StrictAntiOn (F P) (interior P.1) :=
    fun P ↦ strictMonoOn_or_strictAntiOn_of_isMonoContExtOn_iterate f m
      (hpartM.2.2 P.1 P.2).1 (hFmono P) (hFlim P)
  let 𝒰 : Finset (Set (Set.Icc a b)) := partM.image interior
  have hpart_ne : partM.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hc_pos)
  have h𝒰_ne : 𝒰.Nonempty := hpart_ne.image interior
  have h𝒰_open : ∀ U ∈ 𝒰, IsOpen U := fun U hU ↦ by
    rcases Finset.mem_image.mp hU with ⟨_, _, rfl⟩; exact isOpen_interior
  have h𝒰_nonempty : ∀ U ∈ 𝒰, U.Nonempty := fun U hU ↦ by
    rcases Finset.mem_image.mp hU with ⟨P, hP, rfl⟩; exact (hpartM.2.2 P hP).2.1
  have h𝒰_ord : ∀ U ∈ 𝒰, U.OrdConnected := fun U hU ↦ by
    rcases Finset.mem_image.mp hU with ⟨P, hP, rfl⟩; exact ordConnected_interior (hpartM.2.2 P hP).1
  have h𝒰_disj : (𝒰 : Set (Set (Set.Icc a b))).PairwiseDisjoint _root_.id := by
    intro U hU V hV hUV
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hU) with ⟨P, hP, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hV) with ⟨Q, hQ, rfl⟩
    have hPQ : P ≠ Q := fun h ↦ hUV (h ▸ rfl)
    exact (hpartM.1 hP hQ hPQ).mono interior_subset interior_subset
  have h𝒰_cov : (⋃ U ∈ 𝒰, closure U) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨P, hP, hxP⟩ := Set.mem_iUnion₂.mp (hpartM.2.1.symm ▸ Set.mem_univ x)
    refine Set.mem_iUnion₂.mpr ⟨interior P, Finset.mem_image_of_mem interior hP, ?_⟩
    rw [closure_interior_eq_of_ordConnected (hpartM.2.2 P hP).1 (hpartM.2.2 P hP).2.1]
    exact subset_closure hxP
  obtain ⟨M, s, e, hMeq, hM, hs, hesub⟩ := exists_subdiv_of_pairwiseDisjoint_isOpen_ordConnected
    h𝒰_ne h𝒰_open h𝒰_nonempty h𝒰_ord h𝒰_disj h𝒰_cov
  have hM_le : M ≤ monotonePieceCount hab (f^[m]) := by
    rw [hMeq, ← hcard]; exact Finset.card_image_le
  choose P_of hP_mem hP_int using fun i : Fin M ↦ Finset.mem_image.mp (e i).2
  have hIoo_sub : ∀ i : Fin M, Set.Ioo (s i.castSucc) (s i.succ) ⊆ interior (P_of i) := fun i ↦ by
    rw [hP_int i]; exact hesub i
  have hleft_mem : ∀ i : Fin M, i.1 = 0 → PcMap.leftEnd (hab := hab) ∈ P_of i := fun i hi0 ↦ by
    by_contra hnot
    obtain ⟨Q, hQ, hleftQ⟩ :=
      Set.mem_iUnion₂.mp (hpartM.2.1.symm ▸ Set.mem_univ (PcMap.leftEnd (hab := hab)))
    have hQP : P_of i ≠ Q := fun h ↦ hnot (h ▸ hleftQ)
    have hdisj : Disjoint (P_of i) Q := hpartM.1 (hP_mem i) hQ hQP
    obtain ⟨z, hzInt⟩ := (hpartM.2.2 Q hQ).2.1
    obtain ⟨w, hwQ, hlt_w⟩ : ∃ w ∈ Q, PcMap.leftEnd (hab := hab) < w := by
      rcases eq_or_lt_of_le (PcMap.leftEnd_le z) with hzx | hzx
      · rcases Metric.isOpen_iff.mp isOpen_interior z hzInt with ⟨ε, hε, hball⟩
        let w : Set.Icc a b := ⟨min b (a + ε / 2),
          ⟨le_min hab.le (by linarith), min_le_left _ _⟩⟩
        have hlw : PcMap.leftEnd (hab := hab) < w := by
          rw [← Subtype.coe_lt_coe, PcMap.coe_leftEnd (hab := hab)]
          exact lt_min hab (by linarith)
        have hwball : w ∈ Metric.ball z ε := by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, ← hzx, PcMap.coe_leftEnd (hab := hab)]
          have hw1 : a < (w : ℝ) := by
            simpa [PcMap.coe_leftEnd (hab := hab)] using Subtype.coe_lt_coe.mpr hlw
          have hw2 : (w : ℝ) ≤ a + ε / 2 := min_le_right _ _
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        exact ⟨w, interior_subset (hball hwball), hlw⟩
      · exact ⟨z, interior_subset hzInt, hzx⟩
    have hs0 : s i.castSucc = PcMap.leftEnd (hab := hab) :=
      (Fin.ext hi0 : i.castSucc = 0) ▸ hs.isIntervalSubdivision.apply_zero
    let u := min w (s i.succ)
    have hlu : PcMap.leftEnd (hab := hab) < u :=
      lt_min hlt_w (hs0 ▸ hs.apply_castSucc_lt_succ i)
    let t := midIcc (PcMap.leftEnd (hab := hab)) u
    have ht_P : t ∈ P_of i := interior_subset (hIoo_sub i
      ⟨hs0 ▸ lt_midIcc hlu, (midIcc_lt hlu).trans_le (min_le_right _ _)⟩)
    have ht_Q : t ∈ Q := (hpartM.2.2 Q hQ).1.out hleftQ hwQ
      ⟨PcMap.leftEnd_le t, (midIcc_lt hlu).le.trans (min_le_left _ _)⟩
    exact Set.disjoint_left.mp hdisj ht_P ht_Q
  have hright_mem : ∀ i : Fin M, i.1 + 1 = M → PcMap.rightEnd (hab := hab) ∈ P_of i :=
      fun i hiM ↦ by
    by_contra hnot
    obtain ⟨Q, hQ, hrightQ⟩ :=
      Set.mem_iUnion₂.mp (hpartM.2.1.symm ▸ Set.mem_univ (PcMap.rightEnd (hab := hab)))
    have hQP : P_of i ≠ Q := fun h ↦ hnot (h ▸ hrightQ)
    have hdisj : Disjoint (P_of i) Q := hpartM.1 (hP_mem i) hQ hQP
    obtain ⟨z, hzInt⟩ := (hpartM.2.2 Q hQ).2.1
    obtain ⟨w, hwQ, hw_lt⟩ : ∃ w ∈ Q, w < PcMap.rightEnd (hab := hab) := by
      rcases eq_or_lt_of_le (PcMap.le_rightEnd z) with hzx | hzx
      · rcases Metric.isOpen_iff.mp isOpen_interior z hzInt with ⟨ε, hε, hball⟩
        let w : Set.Icc a b := ⟨max a (b - ε / 2),
          ⟨le_max_left _ _, max_le hab.le (by linarith)⟩⟩
        have hwr : w < PcMap.rightEnd (hab := hab) := by
          rw [← Subtype.coe_lt_coe, PcMap.coe_rightEnd (hab := hab)]
          exact max_lt hab (by linarith)
        have hwball : w ∈ Metric.ball z ε := by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hzx, PcMap.coe_rightEnd (hab := hab)]
          have hw1 : b - ε / 2 ≤ (w : ℝ) := le_max_right _ _
          have hw2 : (w : ℝ) < b := by
            simpa [PcMap.coe_rightEnd (hab := hab)] using Subtype.coe_lt_coe.mpr hwr
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        exact ⟨w, interior_subset (hball hwball), hwr⟩
      · exact ⟨z, interior_subset hzInt, hzx⟩
    have hsM : s i.succ = PcMap.rightEnd (hab := hab) :=
      (Fin.ext hiM : i.succ = Fin.last M) ▸ hs.isIntervalSubdivision.apply_last
    let u := max w (s i.castSucc)
    have hur : u < PcMap.rightEnd (hab := hab) :=
      max_lt hw_lt (hsM ▸ hs.apply_castSucc_lt_succ i)
    let t := midIcc u (PcMap.rightEnd (hab := hab))
    have ht_P : t ∈ P_of i := interior_subset (hIoo_sub i
      ⟨(le_max_right _ _).trans_lt (lt_midIcc hur), hsM ▸ midIcc_lt hur⟩)
    have ht_Q : t ∈ Q := (hpartM.2.2 Q hQ).1.out hwQ hrightQ
      ⟨(le_max_left _ _).trans (lt_midIcc hur).le, PcMap.le_rightEnd t⟩
    exact Set.disjoint_left.mp hdisj ht_P ht_Q
  have hcell_sub_int : ∀ i : Fin M, subdivCell s i ⊆ interior (P_of i) := fun i ↦ by
    refine (isOpen_subdivCell s i).subset_interior_iff.mpr fun x hx ↦ ?_
    rcases eq_or_lt_of_le (PcMap.leftEnd_le (hab := hab) x) with hax | hax
    · have hi0 : i.1 = 0 := by
        by_contra h0
        exact hax.not_lt ((PcMap.leftEnd_le (s i.castSucc)).trans_lt (hx.1.resolve_left h0))
      exact hax ▸ hleft_mem i hi0
    · rcases eq_or_lt_of_le (PcMap.le_rightEnd (hab := hab) x) with hxb | hxb
      · have hiM : i.1 + 1 = M := by
          by_contra hM0
          exact hxb.not_lt ((hx.2.resolve_left hM0).trans_le (PcMap.le_rightEnd (s i.succ)))
        exact hxb ▸ hright_mem i hiM
      · have hxIoo : x ∈ Set.Ioo (s i.castSucc) (s i.succ) :=
          ⟨hx.1.elim (fun h0 ↦ (Fin.ext h0 : i.castSucc = 0) ▸
              hs.isIntervalSubdivision.apply_zero.symm ▸ hax) id,
           hx.2.elim (fun hM0 ↦ (Fin.ext hM0 : i.succ = Fin.last M) ▸
              hs.isIntervalSubdivision.apply_last.symm ▸ hxb) id⟩
        exact interior_subset (hIoo_sub i hxIoo)
  let gFun : Set.Icc a b → Set.Icc a b := fun x ↦
    if h : ∃ i : Fin M, x ∈ subdivCell s i then F ⟨P_of (Classical.choose h), hP_mem _⟩ x
    else f^[m] x
  have hgFun_cell : ∀ i : Fin M, ∀ x ∈ subdivCell s i,
      gFun x = F ⟨P_of i, hP_mem i⟩ x := fun i x hx ↦ by
    have hex : ∃ j : Fin M, x ∈ subdivCell s j := ⟨i, hx⟩
    have hch : Classical.choose hex = i := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (lt_of_mem_subdivCell_of_lt hs hlt (Classical.choose_spec hex) hx).false
      · exact (lt_of_mem_subdivCell_of_lt hs hgt hx (Classical.choose_spec hex)).false
    dsimp only [gFun]
    simp only [hex, ↓reduceDIte, hch]
  have hbot_lt_s1 :
      (⟨a, Set.left_mem_Icc.mpr hab.le⟩ : Set.Icc a b) < s (⟨0, hM⟩ : Fin M).succ := by
    have h0 := hs.apply_castSucc_lt_succ ⟨0, hM⟩
    have hcs : (⟨0, hM⟩ : Fin M).castSucc = 0 := Fin.ext rfl
    rw [hcs, hs.isIntervalSubdivision.apply_zero] at h0
    simpa only [← Subtype.coe_lt_coe, PcMap.coe_leftEnd] using h0
  have hsL_lt_top : s (⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M).castSucc <
      (⟨b, Set.right_mem_Icc.mpr hab.le⟩ : Set.Icc a b) := by
    have hL := hs.apply_castSucc_lt_succ ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
    have hsu : (⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M).succ = Fin.last M :=
      Fin.ext (by simp; omega)
    rw [hsu, hs.isIntervalSubdivision.apply_last] at hL
    simpa only [← Subtype.coe_lt_coe, PcMap.coe_rightEnd] using hL
  let g : PcMap hab := {
    toFun := gFun
    numPieces := M
    one_le_numPieces := hM
    pieces := subdivCell s
    isOpen_piece := isOpen_subdivCell s
    nonempty_piece := fun i ↦ ⟨midIcc (s i.castSucc) (s i.succ),
      ⟨Or.inr (lt_midIcc (hs.apply_castSucc_lt_succ i)),
       Or.inr (midIcc_lt (hs.apply_castSucc_lt_succ i))⟩⟩
    ordConnected_piece := fun i ↦ ⟨fun _ hx _ hy _ hz ↦
      ⟨hx.1.elim Or.inl fun h ↦ Or.inr (h.trans_le hz.1),
       hy.2.elim Or.inl fun h ↦ Or.inr (hz.2.trans_lt h)⟩⟩
    pairwise_disjoint := fun i j hij ↦ Set.disjoint_left.mpr fun _ hxi hxj ↦
      (lt_or_gt_of_ne hij).elim (fun h ↦ (lt_of_mem_subdivCell_of_lt hs h hxi hxj).false)
        fun h ↦ (lt_of_mem_subdivCell_of_lt hs h hxj hxi).false
    iUnion_closure_eq_univ := by
      rw [Set.iUnion_congr (closure_subdivCell hs),
        hs.isIntervalSubdivision.iUnion_Icc_castSucc_succ hM]
      ext x; exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ⟨PcMap.leftEnd_le x, PcMap.le_rightEnd x⟩⟩
    continuousOn_piece := fun i ↦
      ((hFcont ⟨P_of i, hP_mem i⟩).mono (hcell_sub_int i)).congr fun x hx ↦ hgFun_cell i x hx
    finite_crit := fun i ↦ by
      refine Set.Finite.subset Set.finite_empty fun x hx ↦ ?_
      rcases isCriticalPoint_iff.mp hx with ⟨hxi, hnot⟩
      have hcont_x : ContinuousAt gFun x :=
        (((hFcont ⟨P_of i, hP_mem i⟩).mono (hcell_sub_int i)).congr
          fun y hy ↦ hgFun_cell i y hy).continuousAt ((isOpen_subdivCell s i).mem_nhds hxi)
      have hinj_cell : Set.InjOn gFun (Set.univ ∩ subdivCell s i) := by
        intro u hu v hv huv
        rw [hgFun_cell i u hu.2, hgFun_cell i v hv.2] at huv
        exact ((hFstrict ⟨P_of i, hP_mem i⟩).elim StrictMonoOn.injOn StrictAntiOn.injOn)
          (hcell_sub_int i hu.2) (hcell_sub_int i hv.2) huv
      exact hnot ⟨hcont_x, Set.univ, Filter.univ_mem, hinj_cell⟩
    sorted := fun hij _ hx _ hy ↦ lt_of_mem_subdivCell_of_lt hs hij hx hy
    continuousAt_bot := by
      let i0 : Fin M := ⟨0, hM⟩
      have hbot_mem : (⟨a, Set.left_mem_Icc.mpr hab.le⟩ : Set.Icc a b) ∈ subdivCell s i0 :=
        ⟨Or.inl rfl, Or.inr hbot_lt_s1⟩
      exact (((hFcont ⟨P_of i0, hP_mem i0⟩).mono (hcell_sub_int i0)).congr
        fun y hy ↦ hgFun_cell i0 y hy).continuousAt ((isOpen_subdivCell s i0).mem_nhds hbot_mem)
    continuousAt_top := by
      let iL : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
      have htop_mem : (⟨b, Set.right_mem_Icc.mpr hab.le⟩ : Set.Icc a b) ∈ subdivCell s iL :=
        ⟨Or.inr hsL_lt_top, Or.inl (by dsimp [iL]; omega)⟩
      exact (((hFcont ⟨P_of iL, hP_mem iL⟩).mono (hcell_sub_int iL)).congr
        fun y hy ↦ hgFun_cell iL y hy).continuousAt ((isOpen_subdivCell s iL).mem_nhds htop_mem)
    bot_mem_piece_zero := ⟨Or.inl rfl, Or.inr hbot_lt_s1⟩
    top_mem_piece_last := ⟨Or.inr hsL_lt_top, Or.inl (by dsimp; omega)⟩ }
  have hg_strict : IsPiecewiseStrictMono g := isPiecewiseStrictMono_iff.mpr fun i ↦ by
    have hF_i := hFstrict ⟨P_of i, hP_mem i⟩
    rcases hF_i with hm | ha
    · exact Or.inl fun x hx y hy hxy ↦ by
        change gFun x < gFun y
        rw [hgFun_cell i x hx, hgFun_cell i y hy]
        exact hm (hcell_sub_int i hx) (hcell_sub_int i hy) hxy
    · exact Or.inr fun x hx y hy hxy ↦ by
        change gFun y < gFun x
        rw [hgFun_cell i x hx, hgFun_cell i y hy]
        exact ha (hcell_sub_int i hx) (hcell_sub_int i hy) hxy
  have hg_eq : ∀ x : Set.Icc a b, x ∉ f.iterBoundarySet m → x ∉ g.boundarySet →
      g x = f^[m] x := fun x hx_m hx_g ↦ by
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (g.mem_iUnion_pieces_iff.mpr hx_g)
    change gFun x = f^[m] x
    rw [hgFun_cell i x hxi]
    have := nhdsNE_neBot_Icc hab x
    exact tendsto_nhds_unique (hFlim ⟨P_of i, hP_mem i⟩ x (hcell_sub_int i hxi))
      (f.continuousAt_iterate_of_notMem_iterBoundarySet hx_m).continuousWithinAt
  have hcov_bound : pcCoverEntropy g Set.univ g.naturalCover ≤
      Real.log (monotonePieceCount hab (f^[m]) : ℝ) := by
    have hne_g : (Set.univ ∩ regularPointsOf g g.boundarySet).Nonempty := by
      simpa [g.regularPoints_eq] using g.nonempty_regularPoints
    have hmap_g : MapsTo g (Set.univ ∩ regularPointsOf g g.boundarySet)
        (Set.univ ∩ regularPointsOf g g.boundarySet) := by
      simpa using mapsTo_regularPointsOf g g.boundarySet
    have hnat_one := (subcoverMincard_pcDynCover_naturalCover g le_rfl).1
    rw [pcDynCover_one, g.pcSdiff_naturalCover_boundarySet, g.regularPoints_eq] at hnat_one
    have hnat_fin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf g g.boundarySet)
        g.naturalCover < ⊤ := hnat_one ▸ WithTop.coe_lt_top _
    rw [pcCoverEntropy_def]
    refine le_of_tendsto (tendsto_coverEntropyOf hne_g hmap_g hnat_fin)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hcard_n := (subcoverMincard_pcDynCover_naturalCover g hn).1
    rw [g.regularPoints_eq] at hcard_n
    let 𝒟n := pcDynCover g g.boundarySet g.naturalCover n
    have hncard_le : 𝒟n.ncard ≤ monotonePieceCount hab (f^[m]) ^ n := by
      let φ : (Fin n → Fin g.numPieces) → Set (Set.Icc a b) :=
        fun p ↦ ⋂ j : Fin n, (g^[j.1]) ⁻¹' g.pieces (p j)
      have hsub_range : 𝒟n ⊆ Set.range φ := fun E hE ↦ by
        obtain ⟨_, p, rfl⟩ := (mem_pcDynCover_naturalCover_iff g hn).mp hE
        exact ⟨p, rfl⟩
      calc
        𝒟n.ncard ≤ (Set.range φ).ncard := Set.ncard_le_ncard hsub_range (Set.finite_range φ)
        _ = (φ '' Set.univ).ncard := by rw [Set.image_univ]
        _ ≤ (Set.univ : Set (Fin n → Fin g.numPieces)).ncard :=
          Set.ncard_image_le (Set.toFinite _)
        _ = Fintype.card (Fin n → Fin g.numPieces) := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        _ = g.numPieces ^ n := by simp
        _ ≤ monotonePieceCount hab (f^[m]) ^ n := Nat.pow_le_pow_left hM_le n
    have hD_pos : (0 : ℝ) < (𝒟n.ncard : ℝ) :=
      Nat.cast_pos.mpr (subcoverMincard_pcDynCover_naturalCover g hn).2
    have hlog_le : Real.log ((Dynamics.subcoverMincard
        (Set.univ ∩ regularPointsOf g g.boundarySet) 𝒟n).toNat : ℝ) ≤
        (n : ℝ) * Real.log (monotonePieceCount hab (f^[m]) : ℝ) := by
      rw [hcard_n, ENat.toNat_natCast]
      have h1 : Real.log (𝒟n.ncard : ℝ) ≤
          Real.log ((monotonePieceCount hab (f^[m]) ^ n : ℕ) : ℝ) :=
        Real.log_le_log hD_pos (Nat.cast_le.mpr hncard_le)
      push_cast at h1
      rwa [Real.log_pow] at h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    calc
      Real.log ((Dynamics.subcoverMincard
          (Set.univ ∩ regularPointsOf g g.boundarySet) 𝒟n).toNat : ℝ) / (n : ℝ)
          ≤ ((n : ℝ) * Real.log (monotonePieceCount hab (f^[m]) : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hlog_le hn_pos.le
      _ = Real.log (monotonePieceCount hab (f^[m]) : ℝ) := by field_simp [hn_pos.ne']
  calc
    (m : EReal) * pcEntropy f Set.univ = entropyOf (f^[m]) (f.iterBoundarySet m) Set.univ :=
      (entropyOf_iterate_eq_mul f m).symm
    _ ≤ pcEntropy g Set.univ := entropyOf_iterate_le_pcEntropy_of_eq_off f g hm hg_eq
    _ = ((pcCoverEntropy g Set.univ g.naturalCover : ℝ) : EReal) :=
      hg_strict.pcEntropy_eq_pcCoverEntropy_naturalCover
    _ ≤ ((Real.log (monotonePieceCount hab (f^[m]) : ℝ) : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr hcov_bound

/-- Upper bound of `Theorem \ref{main2}` (`main.tex:187-193`): for every `PcMap` `f`,
`pcEntropy f Set.univ ≤ ((lapEntropy hab f : ℝ) : EReal)`. -/
theorem pcEntropy_le_lapEntropy {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    pcEntropy f Set.univ ≤ ((lapEntropy hab f : ℝ) : EReal) := by
  have hfin : pcEntropy f Set.univ < ⊤ := pcEntropy_lt_top f
  have hbot : ⊥ < pcEntropy f Set.univ :=
    lt_of_lt_of_le (by simp) (pcEntropy_nonneg f ⟨PcMap.leftEnd (hab := hab), Set.mem_univ _⟩)
  let h : ℝ := (pcEntropy f Set.univ).toReal
  have hh : (h : EReal) = pcEntropy f Set.univ := EReal.coe_toReal hfin.ne hbot.ne'
  rw [← hh, EReal.coe_le_coe_iff, lapEntropy_def]
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨m, hm, rfl⟩
  have hm' : 1 ≤ m := hm
  have hmul : (m : EReal) * (h : EReal) ≤
      ((Real.log (monotonePieceCount hab (f^[m]) : ℝ) : ℝ) : EReal) :=
    hh ▸ pcEntropy_iterate_mul_le_log_monotonePieceCount f hm'
  have hmulR : (m : ℝ) * h ≤ Real.log (monotonePieceCount hab (f^[m]) : ℝ) := by
    rw [show (m : EReal) = ((m : ℝ) : EReal) from rfl, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      at hmul
    exact hmul
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm'
  exact (le_div_iff₀ hm_pos).mpr (by simpa [mul_comm] using hmulR)

/-- **Misiurewicz--Szlenk formula** (`Theorem \ref{main2}`, `main.tex:187-193`): for every `PcMap`
`f`, `pcEntropy f Set.univ = ((lapEntropy hab f : ℝ) : EReal)`, where `lapEntropy hab f` is
`lim_{n → ∞} (log c_n) / n`. -/
theorem pcEntropy_eq_lapEntropy {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    pcEntropy f Set.univ = ((lapEntropy hab f : ℝ) : EReal) :=
  le_antisymm (pcEntropy_le_lapEntropy f) (lapEntropy_le_pcEntropy f)

/-- `Theorem \ref{HTOP.LEQ}` (`main.tex:1162-1167`): for every piecewise strictly monotone `PcMap`
`f`, `h_top(f) = h_top(f, 𝒟) = lim_{n → ∞} (log c_n) / n`. -/
theorem IsPiecewiseStrictMono.pcEntropy_eq_lapEntropy {a b : ℝ} {hab : a < b} {f : PcMap hab}
    (hf : IsPiecewiseStrictMono f) :
    pcEntropy f Set.univ = ((pcCoverEntropy f Set.univ f.naturalCover : ℝ) : EReal) ∧
      pcCoverEntropy f Set.univ f.naturalCover = lapEntropy hab f :=
  ⟨hf.pcEntropy_eq_pcCoverEntropy_naturalCover, EReal.coe_eq_coe_iff.mp
    (hf.pcEntropy_eq_pcCoverEntropy_naturalCover.symm.trans
      (Papers.arxiv_2404_10867.pcEntropy_eq_lapEntropy f))⟩

end MisiurewiczSzlenkUpperBound

section InjectivePcMaps

/-- A `PcMap` is piecewise injective if it is injective over the union of its continuity pieces
(`main.tex:195`). -/
def IsPiecewiseInjective {a b : ℝ} {hab : a < b} (f : PcMap hab) : Prop :=
  Set.InjOn f (⋃ i : Fin f.numPieces, f.pieces i)

/-- Definitional expansion of `IsPiecewiseInjective`. -/
theorem isPiecewiseInjective_def {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    IsPiecewiseInjective f = Set.InjOn f (⋃ i : Fin f.numPieces, f.pieces i) := by rfl

/-- Characterization of `IsPiecewiseInjective`. -/
@[simp, grind =]
theorem isPiecewiseInjective_iff {a b : ℝ} {hab : a < b} {f : PcMap hab} :
    IsPiecewiseInjective f ↔ Set.InjOn f (⋃ i : Fin f.numPieces, f.pieces i) := by rfl

/-- Any piecewise injective `PcMap` has empty critical set (`main.tex:1185`). -/
theorem IsPiecewiseInjective.critSet_eq_empty {a b : ℝ} {hab : a < b} {f : PcMap hab}
    (hf : IsPiecewiseInjective f) : f.critSet = ∅ := by
  ext x
  simp only [PcMap.mem_critSet_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro i hcrit
  rcases isCriticalPoint_iff.mp hcrit with ⟨hxi, hnot⟩
  have hcont : ContinuousAt f x := (f.continuousOn_piece i).continuousAt
    ((f.isOpen_piece i).mem_nhds hxi)
  have hinj : Set.InjOn f (Set.univ ∩ f.pieces i) :=
    (isPiecewiseInjective_iff.mp hf).mono (Set.inter_subset_right.trans (Set.subset_iUnion _ i))
  exact hnot ⟨hcont, Set.univ, Filter.univ_mem, hinj⟩

/-- Every iterate `f^[k]` of a piecewise injective `PcMap` is injective outside
`f.iterBoundarySet k`. -/
theorem IsPiecewiseInjective.injOn_compl_iterBoundarySet {a b : ℝ} {hab : a < b} {f : PcMap hab}
    (hf : IsPiecewiseInjective f) (k : ℕ) :
    Set.InjOn (f^[k]) (f.iterBoundarySet k)ᶜ := by
  intro x hx y hy hxy
  have hback : ∀ m ≤ k, f^[k - m] x = f^[k - m] y := fun m hm ↦ by
    induction m with
    | zero => simpa using hxy
    | succ m ih =>
      have hr : k - (m + 1) < k := by omega
      have hstep := ih (by omega : m ≤ k)
      rw [show k - m = k - (m + 1) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply'] at hstep
      have hx_mem : f^[k - (m + 1)] x ∈ ⋃ i : Fin f.numPieces, f.pieces i :=
        f.mem_iUnion_pieces_iff.mpr fun hbd ↦
          hx (f.mem_iterBoundarySet_iff.mpr ⟨k - (m + 1), hr, hbd⟩)
      have hy_mem : f^[k - (m + 1)] y ∈ ⋃ i : Fin f.numPieces, f.pieces i :=
        f.mem_iUnion_pieces_iff.mpr fun hbd ↦
          hy (f.mem_iterBoundarySet_iff.mpr ⟨k - (m + 1), hr, hbd⟩)
      exact (isPiecewiseInjective_iff.mp hf) hx_mem hy_mem hstep
  simpa using hback k le_rfl

/-- For a piecewise injective `PcMap` `f`, `#(Δ_f^n) ≤ n * (f.numPieces - 1)` for all `n : ℕ`. -/
theorem IsPiecewiseInjective.ncard_iterBoundarySet_le {a b : ℝ} {hab : a < b} {f : PcMap hab}
    (hf : IsPiecewiseInjective f) (n : ℕ) :
    (f.iterBoundarySet n).ncard ≤ n * (f.numPieces - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [f.iterBoundarySet_succ]
    let S : Set (Set.Icc a b) := ((f^[k]) ⁻¹' f.boundarySet) \ f.iterBoundarySet k
    have hSfin : S.Finite :=
      (f.finite_preimage_iterate_set f.finite_boundarySet k).subset Set.sdiff_subset
    have hS_inj : Set.InjOn (f^[k]) S :=
      (hf.injOn_compl_iterBoundarySet k).mono fun _ hx ↦ hx.2
    have hS_img : f^[k] '' S ⊆ f.boundarySet := by
      rintro _ ⟨x, ⟨hx1, _⟩, rfl⟩; exact hx1
    have hS_card : S.ncard ≤ f.numPieces - 1 := by
      calc
        S.ncard = (f^[k] '' S).ncard := (Set.ncard_image_iff hSfin).mpr hS_inj |>.symm
        _ ≤ f.boundarySet.ncard := Set.ncard_le_ncard hS_img f.finite_boundarySet
        _ = f.numPieces - 1 := f.ncard_boundarySet
    have hunion : f.iterBoundarySet k ∪ (f^[k]) ⁻¹' f.boundarySet = f.iterBoundarySet k ∪ S := by
      ext x; simp only [Set.mem_union, Set.mem_sdiff, S]; tauto
    rw [hunion]
    calc
      (f.iterBoundarySet k ∪ S).ncard ≤ (f.iterBoundarySet k).ncard + S.ncard :=
        Set.ncard_union_le _ _
      _ ≤ k * (f.numPieces - 1) + (f.numPieces - 1) := Nat.add_le_add ih hS_card
      _ = (k + 1) * (f.numPieces - 1) := by ring

/-- `Corollary \ref{COSA}` (`main.tex:1187`): for every piecewise injective `PcMap` `f` and
`n ≥ 1`, `c_n ≤ N + (n - 1) * (N - 1)`. -/
theorem IsPiecewiseInjective.monotonePieceCount_iterate_le {a b : ℝ} {hab : a < b}
    {f : PcMap hab} (hf : IsPiecewiseInjective f) {n : ℕ} (hn : 1 ≤ n) :
    monotonePieceCount hab (f^[n]) ≤ f.numPieces + (n - 1) * (f.numPieces - 1) := by
  obtain ⟨M, s, hM, hs, hrange, hdisj, _, _⟩ :=
    f.exists_strictIntervalSubdivision_iterBoundarySet n
  have hcrit_eq : f.critRefinement.iterBoundarySet n = f.iterBoundarySet n := by
    ext x
    simp only [PcMap.mem_iterBoundarySet_iff]
    refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
    rw [funext f.critRefinement_apply, f.boundarySet_critRefinement, hf.critSet_eq_empty,
      Set.union_empty]
  have hdisj_crit : ∀ i : Fin M,
      Disjoint (f.critRefinement.iterBoundarySet n) (Set.Ioo (s i.castSucc) (s i.succ)) :=
    fun i ↦ hcrit_eq ▸ hdisj i
  obtain ⟨part, hpart, hcard⟩ := isMonotonePartition_subdiv_of_disjoint_iterBoundarySet f hM hs
    hdisj_crit
  have hM_le : M + 1 ≤ 2 + (f.iterBoundarySet n).ncard := by
    have hcard_s : (Set.range s).ncard = M + 1 := by
      rw [Set.ncard_range_of_injective hs.strictMono.injective, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    have hfin_ins : (insert (PcMap.rightEnd (hab := hab)) (f.iterBoundarySet n)).Finite :=
      (f.finite_iterBoundarySet n).insert _
    rw [← hcard_s, hrange]
    calc
      (insert (PcMap.leftEnd (hab := hab))
          (insert (PcMap.rightEnd (hab := hab)) (f.iterBoundarySet n))).ncard
          ≤ (insert (PcMap.rightEnd (hab := hab)) (f.iterBoundarySet n)).ncard + 1 :=
        Set.ncard_insert_le _ _
      _ ≤ ((f.iterBoundarySet n).ncard + 1) + 1 :=
        Nat.add_le_add_right (Set.ncard_insert_le _ _) 1
      _ = 2 + (f.iterBoundarySet n).ncard := by ring
  have hN := f.one_le_numPieces
  have hM_bound : M ≤ f.numPieces + (n - 1) * (f.numPieces - 1) := by
    have hbd := hf.ncard_iterBoundarySet_le n
    have hdecomp : 1 + n * (f.numPieces - 1) = f.numPieces + (n - 1) * (f.numPieces - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      simp only [Nat.succ_sub_one, Nat.succ_mul]
      omega
    omega
  exact (monotonePieceCount_le_of_isMonotonePartition (mem_monotonePartitions_iff.mp hpart)).trans
    (hcard.symm ▸ hM_bound)

/-- `Corollary \ref{GIORNO-GIOVANNA}` / `Corollary \ref{COSA}` (`main.tex:197-199, 1181-1200`):
every piecewise injective `PcMap` has zero topological entropy (`pcEntropy f Set.univ = 0`). -/
theorem IsPiecewiseInjective.pcEntropy_eq_zero {a b : ℝ} {hab : a < b} {f : PcMap hab}
    (hf : IsPiecewiseInjective f) :
    pcEntropy f Set.univ = 0 := by
  have hlap_zero : lapEntropy hab f = 0 := by
    refine le_antisymm ?_ (lapEntropy_nonneg hab f)
    have hN : 1 ≤ f.numPieces := f.one_le_numPieces
    have hNpos : (0 : ℝ) < (f.numPieces : ℝ) := Nat.cast_pos.mpr hN
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hconst_div : Tendsto (fun n : ℕ ↦ Real.log (f.numPieces : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsum_lim : Tendsto (fun n : ℕ ↦
        Real.log (n : ℝ) / (n : ℝ) + Real.log (f.numPieces : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa only [add_zero] using hlog_div.add hconst_div
    refine le_of_tendsto_of_tendsto (tendsto_log_monotonePieceCount_div hab f) hsum_lim
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hcn_pos : (0 : ℝ) < (monotonePieceCount hab (f^[n]) : ℝ) :=
      Nat.cast_pos.mpr (one_le_monotonePieceCount_iterate f n)
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hbound : monotonePieceCount hab (f^[n]) ≤ n * f.numPieces := by
      have h1 := hf.monotonePieceCount_iterate_le hn
      have h2 : f.numPieces + (n - 1) * (f.numPieces - 1) ≤ n * f.numPieces := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
        simp only [Nat.succ_sub_one, Nat.succ_mul]
        have hmul : m * (f.numPieces - 1) ≤ m * f.numPieces :=
          Nat.mul_le_mul_left m (Nat.sub_le _ _)
        omega
      exact h1.trans h2
    have hlog : Real.log (monotonePieceCount hab (f^[n]) : ℝ) ≤
        Real.log (n : ℝ) + Real.log (f.numPieces : ℝ) := by
      have h1 := Real.log_le_log hcn_pos (Nat.cast_le.mpr hbound)
      push_cast at h1
      rwa [Real.log_mul hnpos.ne' hNpos.ne'] at h1
    dsimp only
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog hnpos.le
  rw [pcEntropy_eq_lapEntropy f, hlap_zero, EReal.coe_zero]

end InjectivePcMaps

end Papers.arxiv_2404_10867
