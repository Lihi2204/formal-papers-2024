module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.SetAndGraphProps

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Polygonal Line Connectedness and Curve-Class Conditions

Equivalence of connectedness, path connectedness, and polygonal line connectedness for open
Euclidean sets, together with curve-class conditions `(A1)` and `(A2)`, curve subdivision, and
curve concatenation (`sec:curve`) for Kuniyasu Misu, *"A game-theoretic approach to the asymptotic
behavior of solutions to an obstacle problem for the mean curvature flow equation"*
(`arXiv:2403.00358`), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Appendix D: Polygonal Lines and Jordan Curve Extraction -/

/-- A vertex sequence `p : Fin (k + 1) → ℝ^d` forms a polygonal line in `A` if each consecutive
closed segment `segment ℝ (p i.castSucc) (p i.succ)` is contained in `A`. -/
def IsPolygonalLine {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) {k : ℕ}
    (p : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin k, segment ℝ (p i.castSucc) (p i.succ) ⊆ A

/-- Unfolding lemma for `IsPolygonalLine`. -/
theorem isPolygonalLine_def {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) {k : ℕ}
    (p : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) :
    IsPolygonalLine A p ↔ ∀ i : Fin k, segment ℝ (p i.castSucc) (p i.succ) ⊆ A := by
  rw [IsPolygonalLine]

/-- Characterization lemma for `IsPolygonalLine`. -/
@[simp]
theorem isPolygonalLine_iff {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) {k : ℕ}
    (p : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) :
    IsPolygonalLine A p ↔ ∀ i : Fin k, segment ℝ (p i.castSucc) (p i.succ) ⊆ A :=
  Iff.rfl

/-- Every polygonal line in `A` starting in `A` yields a `JoinedIn A` path between endpoints. -/
theorem IsPolygonalLine.joinedIn {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} :
    ∀ {k : ℕ} {p : Fin (k + 1) → EuclideanSpace ℝ (Fin d)},
      IsPolygonalLine A p → p 0 ∈ A → JoinedIn A (p 0) (p (Fin.last k))
  | 0, _, _, hp0 => by simpa [Fin.last_zero] using JoinedIn.refl hp0
  | k + 1, p, hp, _ =>
      let q : Fin (k + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ p i.succ
      have h0 : segment ℝ (p 0) (p 1) ⊆ A := by simpa using hp 0
      have hq : IsPolygonalLine A q := fun i ↦ by
        simpa [q, Fin.castSucc_succ] using hp i.succ
      have hq0 : q 0 ∈ A := by
        simpa [q] using h0 (right_mem_segment ℝ (p 0) (p 1))
      have hrec : JoinedIn A (p 1) (p (Fin.last (k + 1))) := by
        simpa [q, Fin.succ_last] using joinedIn hq hq0
      (JoinedIn.of_segment_subset h0).trans hrec

private lemma IsPolygonalLine.snoc {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    {p : Fin (k + 1) → EuclideanSpace ℝ (Fin d)} (hp : IsPolygonalLine A p)
    {z : EuclideanSpace ℝ (Fin d)} (hz : segment ℝ (p (Fin.last k)) z ⊆ A) :
    IsPolygonalLine A (Fin.snoc p z) := fun i ↦ by
  by_cases hi : i.1 < k
  · let j : Fin k := ⟨i.1, hi⟩
    rw [show i.castSucc = j.castSucc.castSucc from Fin.ext rfl,
      show i.succ = j.succ.castSucc from Fin.ext rfl, Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact hp j
  · have hik : i.1 = k := by omega
    rw [show i.castSucc = (Fin.last k).castSucc from Fin.ext (by simp [hik]),
      show i.succ = Fin.last (k + 1) from Fin.ext (by simp [hik]),
      Fin.snoc_castSucc, Fin.snoc_last]
    exact hz

/-- A set `A ⊆ ℝ^d` is polygonal line connected if any two points in `A` are joined by a
polygonal line in `A`. -/
def IsPolygonalLineConnected {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∃ (k : ℕ) (p : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
    p 0 = x ∧ p (Fin.last k) = y ∧ IsPolygonalLine A p

/-- Unfolding lemma for `IsPolygonalLineConnected`. -/
theorem isPolygonalLineConnected_def {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsPolygonalLineConnected A ↔
      ∀ x ∈ A, ∀ y ∈ A, ∃ (k : ℕ) (p : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
        p 0 = x ∧ p (Fin.last k) = y ∧ IsPolygonalLine A p := by
  rw [IsPolygonalLineConnected]

/-- Characterization lemma for `IsPolygonalLineConnected`. -/
@[simp]
theorem isPolygonalLineConnected_iff {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsPolygonalLineConnected A ↔
      ∀ x ∈ A, ∀ y ∈ A, ∃ (k : ℕ) (p : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
        p 0 = x ∧ p (Fin.last k) = y ∧ IsPolygonalLine A p :=
  Iff.rfl

/-- An open subset of `ℝ^d` is preconnected iff it is polygonal line connected (`sec:curve`). -/
theorem open_preconnected_iff_polygonalLineConnected {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsOpen A) :
    IsPreconnected A ↔ IsPolygonalLineConnected A := by
  refine ⟨fun hconn x hx y hy ↦ ?_, fun hpoly ↦ ?_⟩
  · let O : Set (EuclideanSpace ℝ (Fin d)) :=
      {z ∈ A | ∃ (k : ℕ) (p : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
        p 0 = x ∧ p (Fin.last k) = z ∧ IsPolygonalLine A p}
    have hO_open : IsOpen O := Metric.isOpen_iff.mpr fun u ⟨huA, k, p, hp0, hplast, hp⟩ ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hA u huA
      exact ⟨δ, hδ, fun v hv ↦ ⟨hball hv, k + 1, Fin.snoc p v, by simp [hp0],
        Fin.snoc_last _ _, hp.snoc (hplast ▸
          ((convex_ball u δ).segment_subset (Metric.mem_ball_self hδ) hv).trans hball)⟩⟩
    have hAO_open : IsOpen (A \ O) := Metric.isOpen_iff.mpr fun u ⟨huA, huO⟩ ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hA u huA
      exact ⟨δ, hδ, fun v hv ↦ ⟨hball hv, fun ⟨_, k, p, hp0, hplast, hp⟩ ↦ huO ⟨huA, k + 1,
        Fin.snoc p u, by simp [hp0], Fin.snoc_last _ _, hp.snoc (by
          rw [hplast, segment_symm ℝ v u]
          exact ((convex_ball u δ).segment_subset (Metric.mem_ball_self hδ) hv).trans hball)⟩⟩⟩
    rcases hconn.subset_or_subset hO_open hAO_open disjoint_sdiff_self_right
        (fun z hz ↦ by by_cases hzO : z ∈ O <;> [exact Or.inl hzO; exact Or.inr ⟨hz, hzO⟩])
      with hsub | hsub
    · exact (hsub hy).2
    · exact ((hsub hx).2 ⟨hx, 0, fun _ ↦ x, rfl, rfl, fun i ↦ Fin.elim0 i⟩).elim
  · by_cases hne : A.Nonempty
    · obtain ⟨x, hx⟩ := hne
      exact (IsPathConnected.isConnected ⟨x, hx, fun y hy ↦ by
        obtain ⟨k, p, rfl, rfl, hp⟩ := hpoly x hx y hy; exact hp.joinedIn hx⟩).isPreconnected
    · exact not_nonempty_iff_eq_empty.mp hne ▸ isPreconnected_empty

/-- For an open subset `A ⊆ ℝ^d`, connectedness, path-connectedness, and nonempty polygonal line
connectedness are equivalent (`sec:curve`). -/
theorem open_connected_iff_polygonalLineConnected {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsOpen A) :
    (IsConnected A ↔ IsPathConnected A) ∧
      (IsPathConnected A ↔ A.Nonempty ∧ IsPolygonalLineConnected A) := by
  have h1 := hA.isConnected_iff_isPathConnected
  have h2 : IsConnected A ↔ A.Nonempty ∧ IsPolygonalLineConnected A := by
    simp only [IsConnected, open_preconnected_iff_polygonalLineConnected hA]
  exact ⟨h1, h1.symm.trans h2⟩

/-- For a nonempty open set `A ⊆ ℝ^d`, `A` is connected iff `A` is polygonal line connected. -/
theorem open_connected_iff_polygonalLineConnected_of_nonempty {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsOpen A) (hne : A.Nonempty) :
    IsConnected A ↔ IsPolygonalLineConnected A := by
  simp [IsConnected, hne, open_preconnected_iff_polygonalLineConnected hA]

/-- `S ⊆ ℝ` is a finite union of open intervals `(a i, b i)`. -/
def IsFiniteUnionOfIoo (S : Set ℝ) : Prop :=
  ∃ (m : ℕ) (a b : Fin m → ℝ), S = ⋃ i : Fin m, Set.Ioo (a i) (b i)

/-- Unfolding lemma for `IsFiniteUnionOfIoo`. -/
theorem isFiniteUnionOfIoo_def (S : Set ℝ) :
    IsFiniteUnionOfIoo S ↔ ∃ (m : ℕ) (a b : Fin m → ℝ), S = ⋃ i : Fin m, Set.Ioo (a i) (b i) := by
  rw [IsFiniteUnionOfIoo]

/-- Characterization lemma for `IsFiniteUnionOfIoo`. -/
@[simp]
theorem isFiniteUnionOfIoo_iff (S : Set ℝ) :
    IsFiniteUnionOfIoo S ↔ ∃ (m : ℕ) (a b : Fin m → ℝ), S = ⋃ i : Fin m, Set.Ioo (a i) (b i) :=
  Iff.rfl

theorem isFiniteUnionOfIoo_empty : IsFiniteUnionOfIoo ∅ := ⟨0, Fin.elim0, Fin.elim0, by simp⟩

theorem isFiniteUnionOfIoo_Ioo (a b : ℝ) : IsFiniteUnionOfIoo (Set.Ioo a b) :=
  ⟨1, fun _ ↦ a, fun _ ↦ b, (Set.iUnion_const _).symm⟩

theorem IsFiniteUnionOfIoo.isOpen {S : Set ℝ} (hS : IsFiniteUnionOfIoo S) : IsOpen S := by
  obtain ⟨m, a, b, rfl⟩ := hS; exact isOpen_iUnion fun _ ↦ isOpen_Ioo

theorem IsFiniteUnionOfIoo.union {S T : Set ℝ} (hS : IsFiniteUnionOfIoo S)
    (hT : IsFiniteUnionOfIoo T) : IsFiniteUnionOfIoo (S ∪ T) := by
  obtain ⟨m, a, b, rfl⟩ := hS; obtain ⟨n, c, d, rfl⟩ := hT
  refine ⟨m + n, Fin.append a c, Fin.append b d, ?_⟩
  ext x; simp only [mem_union, mem_iUnion]
  refine ⟨?_, fun ⟨k, hk⟩ ↦ Fin.addCases (fun i hi ↦ Or.inl ⟨i, by simpa using hi⟩)
      (fun j hj ↦ Or.inr ⟨j, by simpa using hj⟩) k hk⟩
  rintro (⟨i, hi⟩ | ⟨j, hj⟩)
  · exact ⟨Fin.castAdd n i, by simpa using hi⟩
  · exact ⟨Fin.natAdd m j, by simpa using hj⟩

theorem IsFiniteUnionOfIoo.inter {S T : Set ℝ} (hS : IsFiniteUnionOfIoo S)
    (hT : IsFiniteUnionOfIoo T) : IsFiniteUnionOfIoo (S ∩ T) := by
  obtain ⟨m, a, b, rfl⟩ := hS; obtain ⟨n, c, d, rfl⟩ := hT
  refine ⟨m * n, fun k ↦ max (a (finProdFinEquiv.symm k).1) (c (finProdFinEquiv.symm k).2),
    fun k ↦ min (b (finProdFinEquiv.symm k).1) (d (finProdFinEquiv.symm k).2), ?_⟩
  ext x; simp only [mem_inter_iff, mem_iUnion, mem_Ioo]
  exact ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ⟨finProdFinEquiv (i, j), by simp [hi.1, hi.2, hj.1, hj.2]⟩,
    fun ⟨k, hk⟩ ↦ ⟨⟨_, (le_max_left _ _).trans_lt hk.1, hk.2.trans_le (min_le_left _ _)⟩,
      ⟨_, (le_max_right _ _).trans_lt hk.1, hk.2.trans_le (min_le_right _ _)⟩⟩⟩

theorem IsFiniteUnionOfIoo.preimage_affine {S : Set ℝ} (hS : IsFiniteUnionOfIoo S) (α : ℝ)
    {β : ℝ} (hβ : 0 < β) (c d : ℝ) :
    IsFiniteUnionOfIoo {t ∈ Set.Ioo c d | α + β * t ∈ S} := by
  obtain ⟨m, a, b, rfl⟩ := hS
  have heq : {t ∈ Set.Ioo c d | α + β * t ∈ ⋃ i : Fin m, Set.Ioo (a i) (b i)} =
      Set.Ioo c d ∩ ⋃ i : Fin m, Set.Ioo ((a i - α) / β) ((b i - α) / β) := by
    ext t; simp only [mem_iUnion, mem_inter_iff, mem_Ioo]
    refine and_congr_right fun _ ↦ exists_congr fun i ↦ ?_
    rw [lt_div_iff₀ hβ, div_lt_iff₀ hβ]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [heq]
  exact (isFiniteUnionOfIoo_Ioo c d).inter ⟨m, fun i ↦ (a i - α) / β, fun i ↦ (b i - α) / β, rfl⟩

private lemma isFiniteUnionOfIoo_Ioo_sdiff_finset (F : Finset ℝ) (a b : ℝ) :
    IsFiniteUnionOfIoo (Set.Ioo a b \ (F : Set ℝ)) := by
  induction F using Finset.induction_on generalizing a b with
  | empty => simpa using isFiniteUnionOfIoo_Ioo a b
  | @insert x F _ ih =>
      have heq : Set.Ioo a b \ (insert x F : Finset ℝ) =
          (Set.Ioo a (min x b) \ F) ∪ (Set.Ioo (max a x) b \ F) := by
        ext t
        simp only [Set.mem_sdiff, Finset.coe_insert, Set.mem_insert_iff, not_or, mem_union,
          mem_Ioo]
        rcases lt_trichotomy t x with hlt | rfl | hgt
        · exact ⟨fun ⟨⟨h1, h2⟩, _, hF⟩ ↦ Or.inl ⟨⟨h1, lt_min hlt h2⟩, hF⟩, by
            rintro (⟨⟨h1, h2⟩, hF⟩ | ⟨⟨h1, _⟩, _⟩)
            · exact ⟨⟨h1, h2.trans_le (min_le_right _ _)⟩, hlt.ne, hF⟩
            · linarith [le_max_right a x]⟩
        · exact ⟨fun ⟨_, hx, _⟩ ↦ (hx rfl).elim, by
            rintro (⟨⟨_, h2⟩, _⟩ | ⟨⟨h1, _⟩, _⟩) <;> linarith [min_le_left t b, le_max_right a t]⟩
        · exact ⟨fun ⟨⟨h1, h2⟩, _, hF⟩ ↦ Or.inr ⟨⟨max_lt h1 hgt, h2⟩, hF⟩, by
            rintro (⟨⟨_, h2⟩, _⟩ | ⟨⟨h1, h2⟩, hF⟩)
            · linarith [min_le_left x b]
            · exact ⟨⟨(le_max_left _ _).trans_lt h1, h2⟩, hgt.ne', hF⟩⟩
      rw [heq]; exact (ih a (min x b)).union (ih (max a x) b)

/-- A subset `S ⊆ (0, 1)` is a finite union of open intervals iff `S` is open and has finite
frontier. -/
theorem isFiniteUnionOfIoo_iff_isOpen_finite_frontier {S : Set ℝ} (hsub : S ⊆ Set.Ioo 0 1) :
    IsFiniteUnionOfIoo S ↔ IsOpen S ∧ (frontier S).Finite := by
  classical
  refine ⟨fun hS ↦ ⟨hS.isOpen, ?_⟩, fun ⟨hopen, hfin⟩ ↦ ?_⟩
  · obtain ⟨m, a, b, rfl⟩ := hS
    have hopenU : IsOpen (⋃ i : Fin m, Set.Ioo (a i) (b i)) := isOpen_iUnion fun _ ↦ isOpen_Ioo
    refine (Set.finite_iUnion fun i : Fin m ↦ Set.toFinite ({a i, b i} : Set ℝ)).subset
      fun t ht ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (by simpa [closure_iUnion] using ht.1)
    have hi_cc := (isClosed_Icc.closure_subset_iff.mpr Ioo_subset_Icc_self) hi
    have hi_not : t ∉ Set.Ioo (a i) (b i) := fun hm ↦
      ht.2 (by rw [hopenU.interior_eq]; exact mem_iUnion.mpr ⟨i, hm⟩)
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rcases eq_or_lt_of_le hi_cc.1 with rfl | h1
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hi_cc.2 with rfl | h2
      · exact Or.inr rfl
      · exact (hi_not ⟨h1, h2⟩).elim
  · obtain ⟨m, a, b, hcov⟩ := isFiniteUnionOfIoo_Ioo_sdiff_finset hfin.toFinset 0 1
    have hS_sub : S ⊆ ⋃ i : Fin m, Set.Ioo (a i) (b i) := by
      rw [← hcov]
      exact fun t ht ↦ ⟨hsub ht, fun hfr ↦ (Finset.mem_coe.mp hfr |> hfin.mem_toFinset.mp).2
        (by rwa [hopen.interior_eq])⟩
    let b' : Fin m → ℝ := fun i ↦ if Set.Ioo (a i) (b i) ⊆ S then b i else a i
    refine ⟨m, a, b', Subset.antisymm (fun t ht ↦ ?_) (iUnion_subset fun i t ht ↦ ?_)⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hS_sub ht)
      have hdisj : Disjoint (Set.Ioo (a i) (b i)) (frontier S) :=
        Set.disjoint_left.mpr fun u hu hfr ↦
          (hcov.symm ▸ mem_iUnion.mpr ⟨i, hu⟩).2 (hfin.mem_toFinset.mpr hfr)
      have hIoo_cov : Set.Ioo (a i) (b i) ⊆ S ∪ (closure S)ᶜ := fun u hu ↦ by
        by_cases hucl : u ∈ closure S
        · exact Or.inl (by_contra fun huS ↦
            hdisj.notMem_of_mem_left hu ⟨hucl, by rwa [hopen.interior_eq]⟩)
        · exact Or.inr hucl
      have hsub_i : Set.Ioo (a i) (b i) ⊆ S :=
        (isPreconnected_Ioo.subset_or_subset hopen isClosed_closure.isOpen_compl
          (disjoint_compl_right.mono_left subset_closure) hIoo_cov).resolve_right
          fun h2 ↦ (h2 hi) (subset_closure ht)
      exact mem_iUnion.mpr ⟨i, by simp only [b']; split_ifs; exact hi⟩
    · dsimp only [b'] at ht; split_ifs at ht with hsub_i
      · exact hsub_i ht
      · simp at ht

/-- Disjoint right-neighborhood from a finite union of open intervals not covering `(r, r + δ)`. -/
theorem exists_Ioo_disjoint_of_not_subset_Ioo {S : Set ℝ} {r s : ℝ} (hrs : r < s)
    (hS : IsFiniteUnionOfIoo S) (hsub : S ⊆ Set.Ioo r s)
    (hnot : ¬ ∃ δ > 0, Set.Ioo r (r + δ) ⊆ S) :
    ∃ δ > 0, Set.Ioo r (r + δ) ∩ S = ∅ := by
  classical
  obtain ⟨m, a, b, rfl⟩ := hS
  let P : Finset (Fin m) := Finset.univ.filter fun i ↦ a i < b i
  have hgt : ∀ i ∈ P, r < a i := fun i hi ↦ by
    have hab : a i < b i := (Finset.mem_filter.mp hi).2
    have hle : r ≤ a i := by
      by_contra hlt; push Not at hlt
      have ht_mem : (a i + min (b i) r) / 2 ∈ Set.Ioo (a i) (b i) :=
        ⟨by linarith [lt_min hab hlt], by linarith [lt_min hab hlt, min_le_left (b i) r]⟩
      have htr : (a i + min (b i) r) / 2 < r := by linarith [lt_min hab hlt, min_le_right (b i) r]
      exact htr.not_ge (hsub (mem_iUnion.mpr ⟨i, ht_mem⟩)).1.le
    refine hle.lt_of_ne fun heq ↦ hnot ⟨b i - r, by linarith, fun t ht ↦
      mem_iUnion.mpr ⟨i, by linarith [heq, ht.1], by linarith [ht.2]⟩⟩
  by_cases hP : P.Nonempty
  · let δ := P.inf' hP (fun i ↦ a i - r)
    have hδ : 0 < δ := by
      obtain ⟨i, hi, heq⟩ := P.exists_mem_eq_inf' hP (fun j ↦ a j - r)
      linarith [hgt i hi]
    refine ⟨δ, hδ, eq_empty_iff_forall_notMem.mpr ?_⟩
    rintro t ⟨ht, hU⟩; obtain ⟨i, hi1, hi2⟩ := mem_iUnion.mp hU
    have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1.trans hi2⟩
    have hle : δ ≤ a i - r := Finset.inf'_le (fun j ↦ a j - r) hiP
    linarith [ht.1, ht.2]
  · refine ⟨s - r, sub_pos.mpr hrs, eq_empty_iff_forall_notMem.mpr ?_⟩
    rintro t ⟨_, hU⟩; obtain ⟨i, hi1, hi2⟩ := mem_iUnion.mp hU
    exact hP ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1.trans hi2⟩⟩

/-- Pointwise injectivity of `f|_S` at `t`: `∀ s ∈ S, f s = f t → s = t` (`sec:curve`). -/
def InjectiveAtOn {α β : Type*} (f : α → β) (S : Set α) (t : α) : Prop :=
  ∀ s ∈ S, f s = f t → s = t

/-- Unfolding lemma for `InjectiveAtOn`. -/
theorem injectiveAtOn_def {α β : Type*} (f : α → β) (S : Set α) (t : α) :
    InjectiveAtOn f S t ↔ ∀ s ∈ S, f s = f t → s = t := by
  rw [InjectiveAtOn]

/-- Characterization lemma for `InjectiveAtOn`. -/
@[simp]
theorem injectiveAtOn_iff {α β : Type*} (f : α → β) (S : Set α) (t : α) :
    InjectiveAtOn f S t ↔ ∀ s ∈ S, f s = f t → s = t :=
  Iff.rfl

/-- Curve-class assumption `(A1)` on `𝒞` and `γMap` (`sec:curve`). -/
def CurveClassCondition (𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2))))
    (γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ C ∈ 𝒞, ContinuousOn (γMap C) (Set.Icc 0 1) ∧
    (γMap C '' Set.Icc 0 1 = C) ∧
    {t ∈ Set.Ioo (0 : ℝ) 1 | ¬ InjectiveAtOn (γMap C) (Set.Ioo 0 1) t}.Finite ∧
    ∀ D ∈ 𝒞, IsFiniteUnionOfIoo {t ∈ Set.Ioo (0 : ℝ) 1 | γMap C t ∉ D}

/-- Unfolding lemma for `CurveClassCondition`. -/
theorem curveClassCondition_def (𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2))))
    (γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)) :
    CurveClassCondition 𝒞 γMap ↔
      ∀ C ∈ 𝒞, ContinuousOn (γMap C) (Set.Icc 0 1) ∧ (γMap C '' Set.Icc 0 1 = C) ∧
        {t ∈ Set.Ioo (0 : ℝ) 1 | ¬ InjectiveAtOn (γMap C) (Set.Ioo 0 1) t}.Finite ∧
        ∀ D ∈ 𝒞, IsFiniteUnionOfIoo {t ∈ Set.Ioo (0 : ℝ) 1 | γMap C t ∉ D} := by
  rw [CurveClassCondition]

/-- Characterization lemma for `CurveClassCondition`. -/
@[simp]
theorem curveClassCondition_iff (𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2))))
    (γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)) :
    CurveClassCondition 𝒞 γMap ↔
      ∀ C ∈ 𝒞, ContinuousOn (γMap C) (Set.Icc 0 1) ∧ (γMap C '' Set.Icc 0 1 = C) ∧
        {t ∈ Set.Ioo (0 : ℝ) 1 | ¬ InjectiveAtOn (γMap C) (Set.Ioo 0 1) t}.Finite ∧
        ∀ D ∈ 𝒞, IsFiniteUnionOfIoo {t ∈ Set.Ioo (0 : ℝ) 1 | γMap C t ∉ D} :=
  Iff.rfl

/-- Closed-curve assumption `(A2)`: `C` is a finite cyclic chain of `N > 0` curves in `𝒞`. -/
def ClosedCurveCondition (𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2))))
    (γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2))
    (C : Set (EuclideanSpace ℝ (Fin 2))) (N : ℕ)
    (CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  0 < N ∧ (∀ i : Fin N, CMap i ∈ 𝒞) ∧ C = ⋃ i : Fin N, CMap i ∧
    ∀ i : Fin N, γMap (CMap i) 1 = γMap (CMap ⟨(i.1 + 1) % N, Nat.mod_lt _ (Fin.pos i)⟩) 0

/-- Unfolding lemma for `ClosedCurveCondition`. -/
theorem closedCurveCondition_def (𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2))))
    (γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2))
    (C : Set (EuclideanSpace ℝ (Fin 2))) (N : ℕ)
    (CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))) :
    ClosedCurveCondition 𝒞 γMap C N CMap ↔
      0 < N ∧ (∀ i : Fin N, CMap i ∈ 𝒞) ∧ C = ⋃ i : Fin N, CMap i ∧
        ∀ i : Fin N, γMap (CMap i) 1 =
          γMap (CMap ⟨(i.1 + 1) % N, Nat.mod_lt _ (Fin.pos i)⟩) 0 := by
  rw [ClosedCurveCondition]

/-- Characterization lemma for `ClosedCurveCondition`. -/
@[simp]
theorem closedCurveCondition_iff (𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2))))
    (γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2))
    (C : Set (EuclideanSpace ℝ (Fin 2))) (N : ℕ)
    (CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))) :
    ClosedCurveCondition 𝒞 γMap C N CMap ↔
      0 < N ∧ (∀ i : Fin N, CMap i ∈ 𝒞) ∧ C = ⋃ i : Fin N, CMap i ∧
        ∀ i : Fin N, γMap (CMap i) 1 =
          γMap (CMap ⟨(i.1 + 1) % N, Nat.mod_lt _ (Fin.pos i)⟩) 0 :=
  Iff.rfl

private lemma finite_preimage_of_finite_noninj {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ_fin : {t ∈ Set.Ioo (0 : ℝ) 1 | ¬ InjectiveAtOn γ (Set.Ioo 0 1) t}.Finite)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : P.Finite) :
    {t ∈ Set.Ioo (0 : ℝ) 1 | γ t ∈ P}.Finite := by
  classical
  have hsub : {t ∈ Set.Ioo (0 : ℝ) 1 | γ t ∈ P} ⊆
      {t ∈ Set.Ioo (0 : ℝ) 1 | ¬ InjectiveAtOn γ (Set.Ioo 0 1) t} ∪
        ⋃ p ∈ P, {t ∈ Set.Ioo (0 : ℝ) 1 | InjectiveAtOn γ (Set.Ioo 0 1) t ∧ γ t = p} := by
    intro t ⟨ht, htp⟩
    by_cases hinj : InjectiveAtOn γ (Set.Ioo 0 1) t
    · exact Or.inr (mem_iUnion₂.mpr ⟨γ t, htp, ht, hinj, rfl⟩)
    · exact Or.inl ⟨ht, hinj⟩
  refine (hγ_fin.union (hP.biUnion fun p _ ↦ ?_)).subset hsub
  by_cases hne : {t ∈ Set.Ioo (0 : ℝ) 1 | InjectiveAtOn γ (Set.Ioo 0 1) t ∧ γ t = p}.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    exact (Set.finite_singleton t₀).subset fun t ht ↦
      Set.mem_singleton_iff.mpr (ht.2.1 t₀ ht₀.1 (ht₀.2.2.trans ht.2.2.symm)).symm
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

private lemma isFiniteUnionOfIoo_notMem_subcurve {γ γ' : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ_cont : ContinuousOn γ (Set.Icc 0 1))
    (hγ_fin : {t ∈ Set.Ioo (0 : ℝ) 1 | ¬ InjectiveAtOn γ (Set.Ioo 0 1) t}.Finite)
    (hγ'_cont : ContinuousOn γ' (Set.Icc 0 1))
    (hγ'_fin : {t ∈ Set.Ioo (0 : ℝ) 1 | ¬ InjectiveAtOn γ' (Set.Ioo 0 1) t}.Finite)
    (hU : IsFiniteUnionOfIoo {t ∈ Set.Ioo (0 : ℝ) 1 | γ t ∉ γ' '' Set.Icc 0 1})
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IsFiniteUnionOfIoo {t ∈ Set.Ioo (0 : ℝ) 1 | γ t ∉ γ' '' Set.Icc 0 a} ∧
      IsFiniteUnionOfIoo {t ∈ Set.Ioo (0 : ℝ) 1 | γ t ∉ γ' '' Set.Icc a 1} := by
  let K₁ := γ' '' Set.Icc 0 a; let K₂ := γ' '' Set.Icc a 1
  have hK₁_closed : IsClosed K₁ :=
    (isCompact_Icc.image_of_continuousOn
      (hγ'_cont.mono (Set.Icc_subset_Icc_right ha.2.le))).isClosed
  have hK₂_closed : IsClosed K₂ :=
    (isCompact_Icc.image_of_continuousOn (hγ'_cont.mono (Set.Icc_subset_Icc_left ha.1.le))).isClosed
  have hK_inter_fin : (K₁ ∩ K₂).Finite := by
    refine ((Set.toFinite ({γ' 0, γ' a, γ' 1} : Set (EuclideanSpace ℝ (Fin 2)))).union
      (hγ'_fin.image γ')).subset ?_
    rintro p ⟨⟨u, hu, rfl⟩, ⟨v, hv, huv⟩⟩
    rcases eq_or_lt_of_le hu.1 with rfl | hu0; · exact Or.inl (Or.inl rfl)
    rcases eq_or_lt_of_le hu.2 with rfl | hua; · exact Or.inl (Or.inr (Or.inl rfl))
    rcases eq_or_lt_of_le hv.1 with rfl | hav; · exact Or.inl (Or.inr (Or.inl huv.symm))
    rcases eq_or_lt_of_le hv.2 with rfl | hv1; · exact Or.inl (Or.inr (Or.inr huv.symm))
    exact Or.inr ⟨u, ⟨⟨hu0, hua.trans ha.2⟩, fun hinj ↦
      (hua.trans hav).ne (hinj v ⟨ha.1.trans hav, hv1⟩ huv).symm⟩, rfl⟩
  have hU_sub : {t ∈ Set.Ioo (0 : ℝ) 1 | γ t ∉ γ' '' Set.Icc 0 1} ⊆ Set.Ioo 0 1 :=
    fun _ h ↦ h.1
  have hU_fr : (frontier {t ∈ Set.Ioo (0 : ℝ) 1 | γ t ∉ γ' '' Set.Icc 0 1}).Finite :=
    ((isFiniteUnionOfIoo_iff_isOpen_finite_frontier hU_sub).mp hU).2
  have hcov_cc : γ' '' Set.Icc 0 1 = K₁ ∪ K₂ := by
    rw [← Set.image_union, Set.Icc_union_Icc_eq_Icc ha.1.le ha.2.le]
  have hpiece : ∀ K K' : Set (EuclideanSpace ℝ (Fin 2)), IsClosed K → IsClosed K' →
      γ' '' Set.Icc 0 1 = K ∪ K' → (K ∩ K').Finite →
      IsFiniteUnionOfIoo {t ∈ Set.Ioo (0 : ℝ) 1 | γ t ∉ K} := by
    intro K K' hK hK' hKK' hKK'_fin
    let W : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 | γ t ∉ K}
    have hW_sub : W ⊆ Set.Ioo 0 1 := fun _ h ↦ h.1
    have hW_open : IsOpen W :=
      (hγ_cont.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hK.isOpen_compl
    refine (isFiniteUnionOfIoo_iff_isOpen_finite_frontier hW_sub).mpr
      ⟨hW_open, (((Set.toFinite ({0, 1} : Set ℝ)).union hU_fr).union
        (finite_preimage_of_finite_noninj hγ_fin hKK'_fin)).subset fun t ht ↦ ?_⟩
    have ht_cc :=
      (isClosed_Icc.closure_subset_iff.mpr fun _ (hx : _ ∈ W) ↦ Ioo_subset_Icc_self hx.1) ht.1
    rcases eq_or_lt_of_le ht_cc.1 with rfl | ht0; · exact Or.inl (Or.inl (Or.inl rfl))
    rcases eq_or_lt_of_le ht_cc.2 with rfl | ht1; · exact Or.inl (Or.inl (Or.inr rfl))
    have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
    have htK : γ t ∈ K := by_contra fun hn ↦ ht.2 (by rw [hW_open.interior_eq]; exact ⟨ht_oo, hn⟩)
    by_cases hUcl : t ∈ closure {u ∈ Set.Ioo (0 : ℝ) 1 | γ u ∉ γ' '' Set.Icc 0 1}
    · exact Or.inl (Or.inr ⟨hUcl, fun hint ↦ (interior_subset hint).2 (hKK' ▸ Or.inl htK)⟩)
    · refine Or.inr ⟨ht_oo, htK, hK'.closure_eq ▸ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
      rw [Metric.mem_closure_iff] at hUcl; push Not at hUcl
      obtain ⟨δ, hδ, hδ_no⟩ := hUcl
      obtain ⟨η, hη, hη_ball⟩ :=
        Metric.continuousWithinAt_iff.mp (hγ_cont t (Ioo_subset_Icc_self ht_oo)) ε hε
      obtain ⟨r, hr_mem, hr_dist⟩ := Metric.mem_closure_iff.mp ht.1 (min δ η) (lt_min hδ hη)
      have hr_cc : γ r ∈ γ' '' Set.Icc 0 1 := by_contra fun hn ↦
        by linarith [hδ_no r ⟨hr_mem.1, hn⟩, hr_dist, min_le_left δ η]
      exact ⟨γ r, (hKK' ▸ hr_cc).resolve_left hr_mem.2, dist_comm (γ t) (γ r) ▸
        hη_ball (Ioo_subset_Icc_self hr_mem.1)
          (dist_comm t r ▸ hr_dist.trans_le (min_le_right _ _))⟩
  exact ⟨hpiece K₁ K₂ hK₁_closed hK₂_closed hcov_cc hK_inter_fin,
    hpiece K₂ K₁ hK₂_closed hK₁_closed (by rw [hcov_cc, union_comm]) (by rwa [inter_comm])⟩

private lemma curveClass_affine_rescale {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hfin : {t ∈ Set.Ioo (0 : ℝ) 1 | ¬ InjectiveAtOn γ (Set.Ioo 0 1) t}.Finite)
    (hout : ∀ D ∈ 𝒞, IsFiniteUnionOfIoo {t ∈ Set.Ioo (0 : ℝ) 1 | γ t ∉ D})
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α + β ≤ 1) :
    let γ' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ γ (α + β * t)
    ContinuousOn γ' (Set.Icc 0 1) ∧ γ' '' Set.Icc 0 1 = γ '' Set.Icc α (α + β) ∧
      {t ∈ Set.Ioo (0 : ℝ) 1 | ¬ InjectiveAtOn γ' (Set.Ioo 0 1) t}.Finite ∧
      ∀ D ∈ 𝒞, IsFiniteUnionOfIoo {t ∈ Set.Ioo (0 : ℝ) 1 | γ' t ∉ D} := by
  let γ' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ γ (α + β * t)
  have hmap_cc : ∀ {t}, t ∈ Set.Icc (0 : ℝ) 1 → α + β * t ∈ Set.Icc α (α + β) := fun ht ↦
    ⟨le_add_of_nonneg_right (mul_nonneg hβ.le ht.1), by nlinarith [ht.2, hβ]⟩
  have hmap_oo : ∀ {t}, t ∈ Set.Ioo (0 : ℝ) 1 → α + β * t ∈ Set.Ioo (0 : ℝ) 1 := fun ht ↦
    ⟨hα.trans_lt (lt_add_of_pos_right α (mul_pos hβ ht.1)), by nlinarith [ht.2, hβ, hαβ]⟩
  refine ⟨hcont.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun _ ht ↦ ⟨hα.trans (hmap_cc ht).1, (hmap_cc ht).2.trans hαβ⟩, ?_, ?_, fun D hD ↦ ?_⟩
  · ext p; simp only [mem_image, mem_Icc]
    refine ⟨fun ⟨t, ht, h⟩ ↦ ⟨α + β * t, hmap_cc ht, h⟩, fun ⟨u, hu, h⟩ ↦ ⟨(u - α) / β,
      ⟨div_nonneg (sub_nonneg.mpr hu.1) hβ.le, (div_le_one hβ).mpr (by linarith [hu.2])⟩,
      by rwa [mul_div_cancel₀ _ hβ.ne', add_sub_cancel]⟩⟩
  · have hinj := (add_right_injective α).comp (mul_right_injective₀ hβ.ne')
    exact (hfin.preimage hinj.injOn).subset fun t ⟨ht, hnot⟩ ↦ ⟨hmap_oo ht, fun hci ↦ hnot
      fun s hs heq ↦ hinj (hci (α + β * s) (hmap_oo hs) heq)⟩
  · have heq : {t ∈ Set.Ioo (0 : ℝ) 1 | γ' t ∉ D} =
        {t ∈ Set.Ioo (0 : ℝ) 1 | α + β * t ∈ {u ∈ Set.Ioo (0 : ℝ) 1 | γ u ∉ D}} := by
      ext t; simp only [mem_Ioo, γ']
      exact ⟨fun ⟨ht, hn⟩ ↦ ⟨ht, hmap_oo ht, hn⟩, fun ⟨ht, _, hn⟩ ↦ ⟨ht, hn⟩⟩
    rw [heq]; exact (hout D hD).preimage_affine α hβ 0 1

/-- Curve-subdivision invariance under `(A1)` (`sec:curve`, repaired `a * t` scaling). -/
theorem curveSubdivision_mem_A1 {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hA1 : CurveClassCondition 𝒞 γMap) {C' : Set (EuclideanSpace ℝ (Fin 2))} (hC' : C' ∈ 𝒞)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    let C₁' := γMap C' '' Set.Icc 0 a
    let C₂' := γMap C' '' Set.Icc a 1
    ∃ γMap' : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2),
      CurveClassCondition (𝒞 ∪ {C₁', C₂'}) γMap' ∧
      γMap' C₁' = (fun t ↦ γMap C' (a * t)) ∧
      (C₂' ≠ C₁' → γMap' C₂' = (fun t ↦ γMap C' (a + (1 - a) * t))) ∧
      (∀ E ∈ 𝒞, E ≠ C₁' → E ≠ C₂' → γMap' E = γMap E) := by
  classical
  let C₁' := γMap C' '' Set.Icc 0 a
  let C₂' := γMap C' '' Set.Icc a 1
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ γMap C' (a * t)
  let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ γMap C' (a + (1 - a) * t)
  let γMap' : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun E ↦ if E = C₁' then γ₁ else if E = C₂' then γ₂ else γMap E
  obtain ⟨hC'_cont, hC'_img, hC'_fin, hC'_out⟩ := hA1 C' hC'
  have h1 := curveClass_affine_rescale hC'_cont hC'_fin hC'_out le_rfl ha.1 (by linarith [ha.2])
  have h2 := curveClass_affine_rescale hC'_cont hC'_fin hC'_out ha.1.le (sub_pos.mpr ha.2)
    (by linarith)
  simp only [zero_add, add_sub_cancel] at h1 h2
  have hmem_prop : ∀ {E : Set (EuclideanSpace ℝ (Fin 2))}, E ∈ 𝒞 ∪ {C₁', C₂'} →
      ContinuousOn (γMap' E) (Set.Icc 0 1) ∧ (γMap' E '' Set.Icc 0 1 = E) ∧
        {t ∈ Set.Ioo (0 : ℝ) 1 | ¬ InjectiveAtOn (γMap' E) (Set.Ioo 0 1) t}.Finite ∧
        ∀ D ∈ 𝒞, IsFiniteUnionOfIoo {t ∈ Set.Ioo (0 : ℝ) 1 | γMap' E t ∉ D} := fun {E} hE ↦ by
    by_cases hE1 : E = C₁'
    · subst hE1; simpa [γMap', γ₁] using h1
    · by_cases hE2 : E = C₂'
      · subst hE2; simpa [γMap', hE1, γ₂] using h2
      · have hEC : E ∈ 𝒞 := by rcases hE with h | rfl | rfl <;> first | exact h | contradiction
        simpa [γMap', hE1, hE2] using hA1 E hEC
  refine ⟨γMap', fun E hE ↦ ?_, by simp [γMap', C₁', γ₁],
    fun hne ↦ by simp [γMap', C₁', C₂', γ₂, hne],
    fun E _ h1' h2' ↦ by simp [γMap', C₁', C₂', h1', h2']⟩
  obtain ⟨hEc, hEi, hEf, hEo⟩ := hmem_prop hE
  refine ⟨hEc, hEi, hEf, fun D hD ↦ ?_⟩
  rcases hD with hDC | rfl | rfl
  · exact hEo D hDC
  · have hEoC' :
        IsFiniteUnionOfIoo {t ∈ Set.Ioo (0 : ℝ) 1 | γMap' E t ∉ γMap C' '' Set.Icc 0 1} := by
      simpa only [hC'_img] using hEo C' hC'
    exact (isFiniteUnionOfIoo_notMem_subcurve hEc hEf hC'_cont hC'_fin hEoC' ha).1
  · have hEoC' :
        IsFiniteUnionOfIoo {t ∈ Set.Ioo (0 : ℝ) 1 | γMap' E t ∉ γMap C' '' Set.Icc 0 1} := by
      simpa only [hC'_img] using hEo C' hC'
    exact (isFiniteUnionOfIoo_notMem_subcurve hEc hEf hC'_cont hC'_fin hEoC' ha).2

/-- Concatenation `γ : ℝ → ℝ²` of curves `CMap 0, ..., CMap (N - 1)` on `[0, N]` (`sec:curve`). -/
def concatCurve (γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2))
    (N : ℕ) (CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  if hN : 0 < N then
    if ht : 0 ≤ t ∧ t < (N : ℝ) then
      γMap (CMap ⟨Nat.floor t, Nat.floor_lt ht.1 |>.mpr ht.2⟩) (t - (Nat.floor t : ℝ))
    else if t = (N : ℝ) then
      γMap (CMap ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) 1
    else 0
  else 0

/-- Unfolding lemma for `concatCurve`. -/
theorem concatCurve_def (γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2))
    (N : ℕ) (CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))) (t : ℝ) :
    concatCurve γMap N CMap t =
      if hN : 0 < N then
        if ht : 0 ≤ t ∧ t < (N : ℝ) then
          γMap (CMap ⟨Nat.floor t, Nat.floor_lt ht.1 |>.mpr ht.2⟩) (t - (Nat.floor t : ℝ))
        else if t = (N : ℝ) then
          γMap (CMap ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) 1
        else 0
      else 0 := by
  rw [concatCurve]

theorem concatCurve_apply_of_mem_Ico
    (γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)) {N : ℕ}
    (CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))) (i : Fin N) {t : ℝ}
    (ht : t ∈ Set.Ico (i.1 : ℝ) (i.1 + 1)) :
    concatCurve γMap N CMap t = γMap (CMap i) (t - (i.1 : ℝ)) := by
  have hN : 0 < N := Fin.pos i
  have ht0 : 0 ≤ t := (Nat.cast_nonneg i.1).trans ht.1
  have htN : t < (N : ℝ) := ht.2.trans_le (by exact_mod_cast i.isLt)
  have hfl : Nat.floor t = i.1 := (Nat.floor_eq_iff ht0).mpr ⟨ht.1, ht.2⟩
  rw [concatCurve_def, dite_eq_left hN, dite_eq_left ⟨ht0, htN⟩]
  simp only [hfl, Fin.eta]

theorem concatCurve_apply_of_mem_Icc
    {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))}
    (hA2 : ClosedCurveCondition 𝒞 γMap C N CMap) (i : Fin N) {t : ℝ}
    (ht : t ∈ Set.Icc (i.1 : ℝ) (i.1 + 1)) :
    concatCurve γMap N CMap t = γMap (CMap i) (t - (i.1 : ℝ)) := by
  have ⟨hN, _, _, hglue⟩ := hA2
  rcases ht.2.lt_or_eq with hlt | rfl
  · exact concatCurve_apply_of_mem_Ico γMap CMap i ⟨ht.1, hlt⟩
  · by_cases hi : i.1 + 1 < N
    · let j : Fin N := ⟨i.1 + 1, hi⟩
      have h1 := concatCurve_apply_of_mem_Ico γMap CMap j ⟨le_rfl, by simp [j]⟩
      have hjeq : (⟨(i.1 + 1) % N, Nat.mod_lt _ (Fin.pos i)⟩ : Fin N) = j :=
        Fin.ext (Nat.mod_eq_of_lt hi)
      rw [show ((i.1 : ℝ) + 1 - (i.1 : ℝ)) = 1 by ring, hglue i, hjeq]
      simpa [j] using h1
    · have hi_lt := i.isLt
      have hiN : i.1 + 1 = N := by omega
      have hN_eq : (i.1 : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hiN
      have hlt : ¬ (0 ≤ (i.1 : ℝ) + 1 ∧ (i.1 : ℝ) + 1 < (N : ℝ)) :=
        fun h ↦ hN_eq.not_lt h.2
      rw [concatCurve_def, dite_eq_left hN, dite_eq_right hlt, ite_eq_left hN_eq]
      have heq : (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N) = i :=
        Fin.ext (by dsimp only; omega)
      rw [heq, show ((i.1 : ℝ) + 1 - (i.1 : ℝ)) = 1 by ring]

/-- Evaluation of `concatCurve` lies in the `floor v`-th curve piece. -/
theorem concatCurve_mem_CMap
    {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))}
    (hA1 : CurveClassCondition 𝒞 γMap) (hA2 : ClosedCurveCondition 𝒞 γMap C N CMap)
    {v : ℝ} (hv0 : 0 ≤ v) (hvN : v < (N : ℝ)) :
    let k : Fin N := ⟨Nat.floor v, (Nat.floor_lt hv0).mpr hvN⟩
    concatCurve γMap N CMap v ∈ CMap k := by
  have ⟨_, h𝒞, _, _⟩ := hA2
  let k : Fin N := ⟨Nat.floor v, (Nat.floor_lt hv0).mpr hvN⟩
  rw [concatCurve_apply_of_mem_Icc hA2 k ⟨Nat.floor_le hv0, (Nat.lt_floor_add_one v).le⟩]
  suffices hmem : γMap (CMap k) (v - (k.1 : ℝ)) ∈ γMap (CMap k) '' Set.Icc 0 1 by
    rwa [(hA1 (CMap k) (h𝒞 k)).2.1] at hmem
  exact ⟨v - (k.1 : ℝ), ⟨sub_nonneg.mpr (Nat.floor_le hv0),
    by linarith [Nat.lt_floor_add_one v]⟩, rfl⟩

theorem concatCurve_zero {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))}
    (hA2 : ClosedCurveCondition 𝒞 γMap C N CMap) :
    concatCurve γMap N CMap 0 =
      γMap (CMap ⟨0, ((closedCurveCondition_iff _ _ _ _ _).mp hA2).1⟩) 0 := by
  have ⟨hN, _, _, _⟩ := hA2
  simpa using concatCurve_apply_of_mem_Icc hA2 ⟨0, hN⟩ ⟨by simp, by simp⟩

theorem concatCurve_zero_eq_end {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))}
    (hA2 : ClosedCurveCondition 𝒞 γMap C N CMap) :
    concatCurve γMap N CMap 0 = concatCurve γMap N CMap (N : ℝ) := by
  have ⟨hN, _, _, hglue⟩ := hA2
  let last : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hN_eq : (last.1 : ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel hN
  have hend := concatCurve_apply_of_mem_Icc hA2 last ⟨by linarith, hN_eq.ge⟩
  rw [show (N : ℝ) - (last.1 : ℝ) = 1 by linarith] at hend
  have hmod : (last.1 + 1) % N = 0 := by
    dsimp only [last]; rw [show N - 1 + 1 = N by omega, Nat.mod_self]
  rw [hend, hglue last, concatCurve_zero hA2]
  congr 2; exact Fin.ext hmod.symm

theorem continuousOn_concatCurve {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))}
    (hA1 : CurveClassCondition 𝒞 γMap) (hA2 : ClosedCurveCondition 𝒞 γMap C N CMap) :
    ContinuousOn (concatCurve γMap N CMap) (Set.Icc 0 (N : ℝ)) := by
  have ⟨_, h𝒞, _, _⟩ := hA2
  have hind : ∀ k : ℕ, k ≤ N → ContinuousOn (concatCurve γMap N CMap) (Set.Icc 0 (k : ℝ)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        let i : Fin N := ⟨k, hk⟩
        have h2 : ContinuousOn (fun t : ℝ ↦ γMap (CMap i) (t - (k : ℝ)))
            (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
          (hA1 (CMap i) (h𝒞 i)).1.comp (continuous_id.sub continuous_const).continuousOn
            fun t ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
        have hu := (ih (Nat.le_of_succ_le hk)).union_of_isClosed
          (h2.congr fun t ht ↦ concatCurve_apply_of_mem_Icc hA2 i ht) isClosed_Icc isClosed_Icc
        rw [Set.Icc_union_Icc_eq_Icc (Nat.cast_nonneg k) (by linarith)] at hu
        simpa [Nat.cast_succ] using hu
  exact hind N le_rfl

theorem concatCurve_image_Icc {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))}
    (hA1 : CurveClassCondition 𝒞 γMap) (hA2 : ClosedCurveCondition 𝒞 γMap C N CMap) :
    concatCurve γMap N CMap '' Set.Icc 0 (N : ℝ) = C := by
  have ⟨hN, h𝒞, hC_eq, _⟩ := hA2
  rw [hC_eq]
  ext p
  simp only [mem_image, mem_Icc, mem_iUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ⟨ht0, htN⟩, rfl⟩
    by_cases ht_lt : t < (N : ℝ)
    · exact ⟨_, concatCurve_mem_CMap hA1 hA2 ht0 ht_lt⟩
    · have ht_eq : t = (N : ℝ) := le_antisymm htN (not_lt.mp ht_lt)
      rw [ht_eq, ← concatCurve_zero_eq_end hA2]
      exact ⟨⟨0, hN⟩, by simpa using concatCurve_mem_CMap hA1 hA2 le_rfl (by exact_mod_cast hN)⟩
  · rintro ⟨i, hp⟩
    rw [← (hA1 (CMap i) (h𝒞 i)).2.1] at hp
    obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := hp
    refine ⟨(i.1 : ℝ) + u, ⟨by positivity, by
      have : (i.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
      linarith⟩, ?_⟩
    rw [concatCurve_apply_of_mem_Icc hA2 i ⟨by linarith, by linarith⟩, add_sub_cancel_left]

end Papers.arxiv_2403_00358
