module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Khodabandehlou, Christian Maes,
   Karel Netočný, "Affine relationships between steady currents", arXiv:2412.05019 (v1),
   https://arxiv.org/abs/2412.05019, DOI: https://doi.org/10.1088/1751-8121/adc8ea. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
public import Papers.arxiv_2412_05019.MutualLinearity

/-!
# Spanning-Tree Representation of Steady Currents and Susceptibility

Formalizes Appendix A (`\label{apkir}`, lines 788–889) of `arXiv:2412.05019v1` under standard
Lean axioms: Kirchhoff's Markov chain tree representation of stationary distributions and steady
currents, decomposition of rooted spanning in-arborescences with respect to an
undirected edge $\{a, b\}$, the spanning-tree susceptibility formula,
equivalence with the first-passage susceptibility and the affine current relation,
and the double-loop bowtie network calculation (Example `\label{ex}`).

## Source correspondence

`current_main.tex` (`arXiv:2412.05019v1`):
- Appendix A: `kirchhoff_stationaryDist_eq`,
  `kirchhoff_totalCurrent_eq`, `treeEdgeSusceptibility`,
  `kirchhoff_affine_current_relation`, and `doubleLoops_*`.

## Formalization Notes

None for this module.
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory DirectedMultigraph

namespace Papers.arxiv_2412_05019

/-! ### 1. Kirchhoff's Markov Chain Tree Formula -/

section KirchhoffTree

variable {V : Type*}

/-- Complete directed graph on vertex set `V` with edge type `V × V`. -/
@[expose] def completeDirectedGraph (V : Type*) : DirectedMultigraph V (V × V) :=
  ⟨Prod.fst, Prod.snd⟩

@[simp, grind =] theorem completeDirectedGraph_src (V : Type*) (e : V × V) :
    (completeDirectedGraph V).src e = e.1 := rfl

@[simp, grind =] theorem completeDirectedGraph_tgt (V : Type*) (e : V × V) :
    (completeDirectedGraph V).tgt e = e.2 := rfl

/-- Off-diagonal transition rate weight assigned to directed edges `e : V × V`. -/
@[expose] noncomputable def offDiagWeight (k : V → V → ℝ) (e : V × V) : ℝ := by
  classical exact if e.1 = e.2 then 0 else k e.1 e.2
theorem offDiagWeight_def [DecidableEq V] (k : V → V → ℝ) (e : V × V) :
    offDiagWeight k e = if e.1 = e.2 then 0 else k e.1 e.2 := by classical simp [offDiagWeight]

@[simp, grind =] theorem offDiagWeight_self (k : V → V → ℝ) (u : V) :
    offDiagWeight k (u, u) = 0 := by classical simp [offDiagWeight]

@[simp, grind =] theorem offDiagWeight_of_ne (k : V → V → ℝ) {u v : V} (huv : u ≠ v) :
    offDiagWeight k (u, v) = k u v := by classical simp [offDiagWeight, huv]

theorem offDiagWeight_nonneg {k : V → V → ℝ} (hk : HasNonnegOffDiag k) (e : V × V) :
    0 ≤ offDiagWeight k e := by
  classical by_cases h : e.1 = e.2
  · simp [offDiagWeight, h]
  · simp only [offDiagWeight, h, ↓reduceIte]; exact hk h

/-- Total weight $w(x) = \sum_{\mathcal{T}_x} w(\mathcal{T}_x)$ of `x`-rooted in-arborescences. -/
@[expose] noncomputable def treeVertexWeight [Fintype V] (k : V → V → ℝ) (x : V) : ℝ :=
  (completeDirectedGraph V).arborescenceWeightSum (offDiagWeight k) x
theorem treeVertexWeight_def [Fintype V] (k : V → V → ℝ) (x : V) :
    treeVertexWeight k x =
      (completeDirectedGraph V).arborescenceWeightSum (offDiagWeight k) x := rfl

/-- Total weight $W = \sum_{y \in V} w(y)$ of all rooted spanning in-arborescences. -/
@[expose] noncomputable def totalTreeWeight [Fintype V] (k : V → V → ℝ) : ℝ :=
  ∑ y : V, treeVertexWeight k y
theorem totalTreeWeight_def [Fintype V] (k : V → V → ℝ) :
    totalTreeWeight k = ∑ y : V, treeVertexWeight k y := rfl

/-- Unnormalized tree current weight $w(j_{xy}) = k(x,y)w(x) - k(y,x)w(y)$. -/
@[expose] noncomputable def treeCurrentWeight [Fintype V] (k : V → V → ℝ) (x y : V) : ℝ :=
  k x y * treeVertexWeight k x - k y x * treeVertexWeight k y
theorem treeCurrentWeight_def [Fintype V] (k : V → V → ℝ) (x y : V) :
    treeCurrentWeight k x y = k x y * treeVertexWeight k x - k y x * treeVertexWeight k y := rfl

theorem treeCurrentWeight_antisymm [Fintype V] (k : V → V → ℝ) (x y : V) :
    treeCurrentWeight k y x = -treeCurrentWeight k x y := by simp only [treeCurrentWeight_def]; ring

theorem treeVertexWeight_nonneg [Fintype V] {k : V → V → ℝ}
    (hk : HasNonnegOffDiag k) (x : V) : 0 ≤ treeVertexWeight k x := by
  rw [treeVertexWeight_def, arborescenceWeightSum_def]
  exact Finset.sum_nonneg fun T _ ↦ Finset.prod_nonneg fun e _ ↦ offDiagWeight_nonneg hk e

private lemma exists_pos_path_of_reflTransGen {k : V → V → ℝ} {u r : V}
    (h : Relation.ReflTransGen (fun a b ↦ 0 < k a b) u r) :
    ∃ (n : ℕ) (f : ℕ → V), f 0 = u ∧ f n = r ∧ ∀ i < n, 0 < k (f i) (f (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ ↦ r, rfl, rfl, fun i hi ↦ by omega⟩
  | @head a b hab _ ih =>
    obtain ⟨n, f, hf0, hfn, hfstep⟩ := ih
    refine ⟨n + 1, fun i ↦ if i = 0 then a else f (i - 1), rfl, by simp [hfn], fun i hi ↦ ?_⟩
    rcases i with _ | i
    · simpa [hf0] using hab
    · simpa using hfstep i (by omega)

/-- Every root `r` of an irreducible nonnegative off-diagonal kernel satisfies $w(r) > 0$. -/
theorem treeVertexWeight_pos_of_isIrreducibleRate [Fintype V]
    {k : V → V → ℝ} (hk : HasNonnegOffDiag k) (hIrr : IsIrreducibleRate k) (r : V) :
    0 < treeVertexWeight k r := by
  classical
  let hex : ∀ u : V, ∃ n : ℕ, ∃ f : ℕ → V,
      f 0 = u ∧ f n = r ∧ ∀ i < n, 0 < k (f i) (f (i + 1)) :=
    fun u ↦ exists_pos_path_of_reflTransGen (hIrr.2 u r)
  let dist : V → ℕ := fun u ↦ Nat.find (hex u)
  have hstep_ex : ∀ u : V, u ≠ r → ∃ w : V, 0 < k u w ∧ dist w < dist u := by
    intro u hur; obtain ⟨f, hf0, hfr, hfstep⟩ := Nat.find_spec (hex u)
    have hpos : 0 < dist u := by
      by_contra hz; have h0 : Nat.find (hex u) = 0 := Nat.eq_zero_of_not_pos hz
      rw [h0] at hfr; exact hur (hf0.symm.trans hfr)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.mpr hpos
    have hm' : Nat.find (hex u) = m + 1 := hm
    refine ⟨f 1, by have h0 := hfstep 0 (by omega); rwa [hf0] at h0, ?_⟩
    have hex1 : ∃ g : ℕ → V, g 0 = f 1 ∧ g m = r ∧ ∀ i < m, 0 < k (g i) (g (i + 1)) :=
      ⟨fun i ↦ f (i + 1), rfl, by change f (m + 1) = r; rw [← hm']; exact hfr,
       fun i hi ↦ hfstep (i + 1) (by omega)⟩
    have hle : Nat.find (hex (f 1)) ≤ m := Nat.find_le hex1
    change Nat.find (hex (f 1)) < Nat.find (hex u); omega
  let φ : {v : V // v ≠ r} → V × V := fun v ↦ (v.1, (hstep_ex v.1 v.2).choose)
  have hφ_pos : ∀ v, 0 < k (φ v).1 (φ v).2 := fun v ↦ (hstep_ex v.1 v.2).choose_spec.1
  have hφ_lt : ∀ v, dist (φ v).2 < dist v.1 := fun v ↦ (hstep_ex v.1 v.2).choose_spec.2
  have hφ_ne : ∀ v, (φ v).1 ≠ (φ v).2 := fun v heq ↦ by
    have hlt := hφ_lt v; rw [← heq] at hlt; exact lt_irrefl _ hlt
  have hreach : ∀ (d : ℕ) (u : V), dist u ≤ d →
      Relation.ReflTransGen (fun x y ↦ ∃ hv : x ≠ r, (φ ⟨x, hv⟩).2 = y) u r := by
    intro d; induction d with
    | zero =>
      intro u hu; have h0 : Nat.find (hex u) = 0 := Nat.eq_zero_of_le_zero hu
      obtain ⟨f, hf0, hfr, _⟩ := Nat.find_spec (hex u)
      rw [h0] at hfr; have hur : u = r := hf0.symm.trans hfr; subst hur
      exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro u hu; by_cases hur : u = r
      · subst hur; exact Relation.ReflTransGen.refl
      · have hlt := hφ_lt ⟨u, hur⟩; dsimp only [φ] at hlt
        exact Relation.ReflTransGen.head ⟨hur, rfl⟩ (ih _ (by dsimp only [φ]; omega))
  let T₀ := ((completeDirectedGraph V).inArborescenceEquivAcyclicChoice r).symm
    ⟨φ, ⟨fun _ ↦ rfl, fun v ↦ hreach (dist v.1) v.1 le_rfl⟩⟩
  have hprod_pos : 0 < ∏ e ∈ T₀.1, offDiagWeight k e := by
    refine Finset.prod_pos fun e he ↦ ?_
    rw [mem_inArborescenceEquivAcyclicChoice_symm] at he
    obtain ⟨v, rfl⟩ := he; rw [offDiagWeight_of_ne k (hφ_ne v)]; exact hφ_pos v
  rw [treeVertexWeight_def, arborescenceWeightSum_def]
  exact Finset.sum_pos' (fun T _ ↦ Finset.prod_nonneg fun e _ ↦ offDiagWeight_nonneg hk e)
    ⟨T₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T₀.2⟩, hprod_pos⟩

theorem totalTreeWeight_pos_of_isIrreducibleRate [Fintype V]
    {k : V → V → ℝ} (hk : HasNonnegOffDiag k) (hIrr : IsIrreducibleRate k) :
    0 < totalTreeWeight k := by
  obtain ⟨r⟩ := hIrr.1; rw [totalTreeWeight_def]
  exact Finset.sum_pos' (fun y _ ↦ treeVertexWeight_nonneg hk y)
    ⟨r, Finset.mem_univ r, treeVertexWeight_pos_of_isIrreducibleRate hk hIrr r⟩

private lemma outLaplacianMatrix_completeDirectedGraph_apply [Fintype V] [DecidableEq V]
    (k : V → V → ℝ) (u v : V) :
    ((completeDirectedGraph V).outLaplacianMatrix (offDiagWeight k)) u v =
      (if u = v then ∑ y : V, offDiagWeight k (u, y) else 0) - offDiagWeight k (u, v) := by
  let G := completeDirectedGraph V
  simp only [outLaplacianMatrix_apply]; congr 1
  · by_cases huv : u = v
    · simp only [huv, ite_true]
      refine Finset.sum_bij (fun e _ ↦ e.2) (fun _ _ ↦ Finset.mem_univ _)
        (fun e₁ he₁ e₂ he₂ heq ↦ Prod.ext
          (((G.mem_outEdges v e₁).mp he₁).trans ((G.mem_outEdges v e₂).mp he₂).symm) heq)
        (fun y _ ↦ ⟨(v, y), (G.mem_outEdges v (v, y)).mpr rfl, rfl⟩)
        (fun e he ↦ congrArg (offDiagWeight k) (Prod.ext ((G.mem_outEdges v e).mp he) rfl))
    · simp [huv]
  · have hfilt : (G.outEdges u).filter (fun e ↦ G.tgt e = v) = {(u, v)} := by
      ext e; simp only [mem_outEdges, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2, fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
    rw [hfilt, Finset.sum_singleton]

/-- The spanning in-arborescence weight vector $w$ satisfies $(L^\dagger w)(x) = 0$. -/
theorem forwardGenerator_treeVertexWeight_eq_zero [Fintype V] (k : V → V → ℝ) (x : V) :
    forwardGenerator k (treeVertexWeight k) x = 0 := by
  classical
  let G := completeDirectedGraph V
  let L := G.outLaplacianMatrix (offDiagWeight k)
  have hvec : (∑ u : V, treeVertexWeight k u * L u x) =
      -forwardGenerator k (treeVertexWeight k) x := by
    simp only [L, G, outLaplacianMatrix_completeDirectedGraph_apply, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.mul_sum]
    rw [forwardGenerator_apply, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp only [offDiagWeight_self, mul_zero, sub_self]; ring
    · simp only [offDiagWeight_of_ne k hxy, offDiagWeight_of_ne k (Ne.symm hxy)]; ring
  have hmul : ∑ u : V, treeVertexWeight k u * L u x = 0 := by
    have hadj : ∑ u : V, treeVertexWeight k u * L u x = (L.adjugate * L) x x := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [G.adjugate_outLaplacianMatrix (offDiagWeight k) x u]; rfl
    have : Nonempty V := ⟨x⟩
    rw [hadj, Matrix.adjugate_mul, G.det_outLaplacianMatrix_eq_zero, zero_smul, Matrix.zero_apply]
  linarith

/-- Kirchhoff's Markov chain tree theorem: $\rho(x) = w(x)/W$ is stationary. -/
theorem kirchhoff_isStationaryDist [Fintype V]
    {k : V → V → ℝ} (hk : HasNonnegOffDiag k) (hIrr : IsIrreducibleRate k) :
    IsStationaryDist k (fun x ↦ treeVertexWeight k x / totalTreeWeight k) := by
  have hW : 0 < totalTreeWeight k := totalTreeWeight_pos_of_isIrreducibleRate hk hIrr
  refine ⟨fun x ↦ div_pos (treeVertexWeight_pos_of_isIrreducibleRate hk hIrr x) hW,
    by simp only [← Finset.sum_div, ← totalTreeWeight_def, div_self hW.ne'], fun x ↦ ?_⟩
  have hlin : forwardGenerator k (fun y ↦ treeVertexWeight k y / totalTreeWeight k) x =
      forwardGenerator k (treeVertexWeight k) x / totalTreeWeight k := by
    simp only [forwardGenerator_apply, mul_div_assoc', ← sub_div, ← Finset.sum_div]
  rw [hlin, forwardGenerator_treeVertexWeight_eq_zero, zero_div]

theorem existsUnique_isStationaryDist_of_isIrreducibleRate [Fintype V]
    {k : V → V → ℝ} (hk : HasNonnegOffDiag k) (hIrr : IsIrreducibleRate k) :
    ∃! ρ : V → ℝ, IsStationaryDist k ρ :=
  ⟨fun x ↦ treeVertexWeight k x / totalTreeWeight k, kirchhoff_isStationaryDist hk hIrr,
    fun _ hρ ↦ IsStationaryDist.unique_of_isIrreducibleRate hk hIrr hρ
      (kirchhoff_isStationaryDist hk hIrr)⟩

/-- Kirchhoff's stationary distribution identity: $\rho(x) = w(x)/W$. -/
theorem kirchhoff_stationaryDist_eq [Fintype V]
    {k : V → V → ℝ} {ρ : V → ℝ} (hk : HasNonnegOffDiag k) (hIrr : IsIrreducibleRate k)
    (hρ : IsStationaryDist k ρ) (x : V) :
    ρ x = treeVertexWeight k x / totalTreeWeight k :=
  congrFun (IsStationaryDist.unique_of_isIrreducibleRate hk hIrr hρ
    (kirchhoff_isStationaryDist hk hIrr)) x

/-- Kirchhoff's steady current identity (`\label{kir}`, Eq. (A.3)): $j(x,y) = w(j_{xy})/W$. -/
theorem kirchhoff_totalCurrent_eq [Fintype V]
    {k : V → V → ℝ} {ρ : V → ℝ} (hk : HasNonnegOffDiag k) (hIrr : IsIrreducibleRate k)
    (hρ : IsStationaryDist k ρ) (x y : V) :
    totalCurrent k ρ x y = treeCurrentWeight k x y / totalTreeWeight k := by
  simp only [totalCurrent_apply, kirchhoff_stationaryDist_eq hk hIrr hρ,
    treeCurrentWeight_def, mul_div_assoc', sub_div]

end KirchhoffTree

/-! ### 2. Spanning-Tree Decomposition and Susceptibility -/

section TreeDecomposition

variable {V : Type*}

/-- Weight sum $w^0(u)$ of `u`-rooted spanning in-arborescences avoiding `(a, b)` and `(b, a)`. -/
@[expose] noncomputable def treeVertexWeightWithout [Fintype V] (k : V → V → ℝ)
    (a b u : V) : ℝ := by
  classical
  exact ∑ T ∈ Finset.univ.filter (fun T : Finset (V × V) ↦
    (completeDirectedGraph V).IsInArborescence u T ∧ (a, b) ∉ T ∧ (b, a) ∉ T),
    ∏ e ∈ T, offDiagWeight k e

/-- Weight sum $w^{(a,b)}(u)$ of `u`-rooted spanning in-arborescences containing `(a, b)`. -/
@[expose] noncomputable def treeVertexWeightWith [Fintype V] (k : V → V → ℝ)
    (a b u : V) : ℝ := by
  classical
  exact ∑ T ∈ Finset.univ.filter (fun T : Finset (V × V) ↦
    (completeDirectedGraph V).IsInArborescence u T ∧ (a, b) ∈ T), ∏ e ∈ T, offDiagWeight k e

/-- Total weight $W^0 = \sum_u w^0(u)$. -/
@[expose] noncomputable def totalTreeWeightWithout [Fintype V] (k : V → V → ℝ) (a b : V) : ℝ :=
  ∑ u : V, treeVertexWeightWithout k a b u
theorem totalTreeWeightWithout_def [Fintype V] (k : V → V → ℝ) (a b : V) :
    totalTreeWeightWithout k a b = ∑ u : V, treeVertexWeightWithout k a b u := rfl

/-- Total weight $W^{(a,b)} = \sum_u w^{(a,b)}(u)$. -/
@[expose] noncomputable def totalTreeWeightWith [Fintype V] (k : V → V → ℝ) (a b : V) : ℝ :=
  ∑ u : V, treeVertexWeightWith k a b u
theorem totalTreeWeightWith_def [Fintype V] (k : V → V → ℝ) (a b : V) :
    totalTreeWeightWith k a b = ∑ u : V, treeVertexWeightWith k a b u := rfl

/-- Unnormalized current weight $w^0(j_{xy}) = w^0(x)k(x,y) - w^0(y)k(y,x)$. -/
@[expose] noncomputable def treeCurrentWeightWithout [Fintype V] (k : V → V → ℝ)
    (a b x y : V) : ℝ :=
  treeVertexWeightWithout k a b x * k x y - treeVertexWeightWithout k a b y * k y x
theorem treeCurrentWeightWithout_def [Fintype V] (k : V → V → ℝ) (a b x y : V) :
    treeCurrentWeightWithout k a b x y =
      treeVertexWeightWithout k a b x * k x y - treeVertexWeightWithout k a b y * k y x := rfl

/-- Unnormalized current weight $w^{(a,b)}(j_{xy}) = w^{(a,b)}(x)k(x,y) - w^{(a,b)}(y)k(y,x)$. -/
@[expose] noncomputable def treeCurrentWeightWith [Fintype V] (k : V → V → ℝ)
    (a b x y : V) : ℝ :=
  treeVertexWeightWith k a b x * k x y - treeVertexWeightWith k a b y * k y x
theorem treeCurrentWeightWith_def [Fintype V] (k : V → V → ℝ) (a b x y : V) :
    treeCurrentWeightWith k a b x y =
      treeVertexWeightWith k a b x * k x y - treeVertexWeightWith k a b y * k y x := rfl

/-- Unperturbed spanning-tree current $j^0(x, y) = w^0(j_{xy}) / W^0$. -/
@[expose] noncomputable def treeBaseCurrent [Fintype V] (k : V → V → ℝ) (a b x y : V) : ℝ :=
  treeCurrentWeightWithout k a b x y / totalTreeWeightWithout k a b
theorem treeBaseCurrent_def [Fintype V] (k : V → V → ℝ) (a b x y : V) :
    treeBaseCurrent k a b x y =
      treeCurrentWeightWithout k a b x y / totalTreeWeightWithout k a b := rfl

/-- Spanning-tree current-current susceptibility:
$\lambda^0(ab, (x, y)) = (w^{(a,b)}(j_{xy}) - j^0(x, y)\,W^{(a,b)}) / (k(a, b)\,w^0(a))$. -/
@[expose] noncomputable def treeEdgeSusceptibility [Fintype V] (k : V → V → ℝ)
    (a b x y : V) : ℝ :=
  (treeCurrentWeightWith k a b x y - treeBaseCurrent k a b x y * totalTreeWeightWith k a b) /
    (k a b * treeVertexWeightWithout k a b a)
theorem treeEdgeSusceptibility_def [Fintype V] (k : V → V → ℝ) (a b x y : V) :
    treeEdgeSusceptibility k a b x y =
      (treeCurrentWeightWith k a b x y - treeBaseCurrent k a b x y * totalTreeWeightWith k a b) /
        (k a b * treeVertexWeightWithout k a b a) := rfl

/-- Rate kernel obtained by deleting both directions of $\{a, b\}$. -/
@[expose] noncomputable def deleteUndirectedEdge (k : V → V → ℝ) (a b u v : V) : ℝ := by
  classical exact if (u, v) = (a, b) ∨ (u, v) = (b, a) then 0 else k u v
theorem deleteUndirectedEdge_def [DecidableEq V] (k : V → V → ℝ) (a b u v : V) :
    deleteUndirectedEdge k a b u v =
      if (u, v) = (a, b) ∨ (u, v) = (b, a) then 0 else k u v := by
  classical simp [deleteUndirectedEdge]

theorem deleteUndirectedEdge_comm (k : V → V → ℝ) (a b : V) :
    deleteUndirectedEdge k a b = deleteUndirectedEdge k b a := by
  classical ext u v; simp only [deleteUndirectedEdge_def, or_comm]

theorem deleteUndirectedEdge_hasNonnegOffDiag {k : V → V → ℝ}
    (hk : HasNonnegOffDiag k) (a b : V) :
    HasNonnegOffDiag (deleteUndirectedEdge k a b) := by
  classical intro u v huv; dsimp only [deleteUndirectedEdge]; split_ifs
  · exact le_rfl
  · exact hk huv

/-- Rate kernel obtained by setting the directed rate on `(a, b)` to `c`. -/
@[expose] noncomputable def setDirectedEdgeWeight (k : V → V → ℝ) (a b : V) (c : ℝ)
    (u v : V) : ℝ := by
  classical exact if (u, v) = (a, b) then c else k u v

/-- Unit-rate factor obtained by setting $k(a,b) = 1$. -/
@[expose] noncomputable def treeVertexWeightWithUnit [Fintype V] (k : V → V → ℝ)
    (a b u : V) : ℝ :=
  treeVertexWeightWith (setDirectedEdgeWeight k a b 1) a b u

private lemma not_both_edges_of_isInArborescence {u a b : V} {T : Finset (V × V)}
    (hT : (completeDirectedGraph V).IsInArborescence u T)
    (hab : (a, b) ∈ T) (hba : (b, a) ∈ T) : False :=
  ((completeDirectedGraph V).isInArborescence_iff_no_cycle u T).mp hT |>.2.2 a
    (Relation.TransGen.tail (Relation.TransGen.single ⟨(a, b), hab, rfl, rfl⟩)
      ⟨(b, a), hba, rfl, rfl⟩)

theorem treeVertexWeightWithout_symm [Fintype V] (k : V → V → ℝ) (a b u : V) :
    treeVertexWeightWithout k a b u = treeVertexWeightWithout k b a u := by
  classical dsimp only [treeVertexWeightWithout]; congr 1; ext T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto

theorem totalTreeWeightWithout_symm [Fintype V] (k : V → V → ℝ) (a b : V) :
    totalTreeWeightWithout k a b = totalTreeWeightWithout k b a := by
  simp only [totalTreeWeightWithout_def, treeVertexWeightWithout_symm]

theorem treeBaseCurrent_symm [Fintype V] (k : V → V → ℝ) (a b x y : V) :
    treeBaseCurrent k a b x y = treeBaseCurrent k b a x y := by
  simp only [treeBaseCurrent_def, treeCurrentWeightWithout_def, treeVertexWeightWithout_symm,
    totalTreeWeightWithout_symm]

/-- Partition of `u`-rooted arborescence weights into trees avoiding $\{a, b\}$, containing
`(a, b)`, and containing `(b, a)`. -/
theorem treeVertexWeight_eq_without_add_with [Fintype V] (k : V → V → ℝ) (a b u : V) :
    treeVertexWeight k u =
      treeVertexWeightWithout k a b u + treeVertexWeightWith k a b u +
        treeVertexWeightWith k b a u := by
  classical
  rw [treeVertexWeight_def, arborescenceWeightSum_def]
  dsimp only [treeVertexWeightWithout, treeVertexWeightWith]
  let S := Finset.univ.filter ((completeDirectedGraph V).IsInArborescence u)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun T ↦ (a, b) ∉ T ∧ (b, a) ∉ T),
    ← Finset.sum_filter_add_sum_filter_not (S.filter (fun T ↦ ¬((a, b) ∉ T ∧ (b, a) ∉ T)))
      (fun T ↦ (a, b) ∈ T), add_assoc]
  congr 1; · congr 1; ext T; simp [S]
  congr 1; · congr 1; ext T; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  congr 1; ext T; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨hT, hnot⟩, hnab⟩ ↦ ⟨hT, by tauto⟩, fun ⟨hT, hba⟩ ↦
    ⟨⟨hT, by tauto⟩, fun hab ↦ not_both_edges_of_isInArborescence hT hab hba⟩⟩

theorem totalTreeWeight_eq_without_add_with [Fintype V] (k : V → V → ℝ) (a b : V) :
    totalTreeWeight k =
      totalTreeWeightWithout k a b + totalTreeWeightWith k a b + totalTreeWeightWith k b a := by
  simp only [totalTreeWeight_def, totalTreeWeightWithout_def, totalTreeWeightWith_def,
    treeVertexWeight_eq_without_add_with k a b, Finset.sum_add_distrib]

theorem treeCurrentWeight_eq_without_add_with [Fintype V] (k : V → V → ℝ) (a b x y : V) :
    treeCurrentWeight k x y =
      treeCurrentWeightWithout k a b x y + treeCurrentWeightWith k a b x y +
        treeCurrentWeightWith k b a x y := by
  simp only [treeCurrentWeight_def, treeCurrentWeightWithout_def, treeCurrentWeightWith_def,
    treeVertexWeight_eq_without_add_with k a b]; ring

/-- Deleting $\{a, b\}$ from the rate kernel yields $w^0(u)$. -/
theorem treeVertexWeightWithout_eq_deleteEdge [Fintype V] (k : V → V → ℝ) (a b u : V) :
    treeVertexWeight (deleteUndirectedEdge k a b) u = treeVertexWeightWithout k a b u := by
  classical
  rw [treeVertexWeight_def, arborescenceWeightSum_def]
  dsimp only [treeVertexWeightWithout]
  let S := Finset.univ.filter ((completeDirectedGraph V).IsInArborescence u)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun T ↦ (a, b) ∉ T ∧ (b, a) ∉ T)]
  have h0 : ∑ T ∈ S.filter (fun T ↦ ¬((a, b) ∉ T ∧ (b, a) ∉ T)),
      ∏ e ∈ T, offDiagWeight (deleteUndirectedEdge k a b) e = 0 := by
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    have hnot := (Finset.mem_filter.mp hT).2
    have hex : ∃ e ∈ T, e = (a, b) ∨ e = (b, a) := by
      by_cases hab : (a, b) ∈ T
      · exact ⟨(a, b), hab, Or.inl rfl⟩
      · exact ⟨(b, a), by tauto, Or.inr rfl⟩
    obtain ⟨e₀, he₀, he₀_eq⟩ := hex
    exact Finset.prod_eq_zero he₀ (by simp [offDiagWeight_def, deleteUndirectedEdge_def, he₀_eq])
  rw [h0, add_zero, show S.filter (fun T ↦ (a, b) ∉ T ∧ (b, a) ∉ T) = Finset.univ.filter (fun T ↦
    (completeDirectedGraph V).IsInArborescence u T ∧ (a, b) ∉ T ∧ (b, a) ∉ T) by ext T; simp [S]]
  refine Finset.sum_congr rfl fun T hT ↦ Finset.prod_congr rfl fun e he ↦ ?_
  have havoid := (Finset.mem_filter.mp hT).2.2
  simp [offDiagWeight_def, deleteUndirectedEdge_def,
    show e ≠ (a, b) from fun h ↦ havoid.1 (h ▸ he),
    show e ≠ (b, a) from fun h ↦ havoid.2 (h ▸ he)]

theorem totalTreeWeightWithout_eq_deleteEdge [Fintype V] (k : V → V → ℝ) (a b : V) :
    totalTreeWeight (deleteUndirectedEdge k a b) = totalTreeWeightWithout k a b := by
  simp only [totalTreeWeight_def, totalTreeWeightWithout_def, treeVertexWeightWithout_eq_deleteEdge]

/-- $j^0(x, y)$ coincides with the steady current of the edge-deleted kernel $k^0$. -/
theorem treeBaseCurrent_eq_totalCurrent_deleteEdge [Fintype V]
    {k : V → V → ℝ} {ρ₀ : V → ℝ} {a b x y : V}
    (hk₀ : HasNonnegOffDiag (deleteUndirectedEdge k a b))
    (hIrr₀ : IsIrreducibleRate (deleteUndirectedEdge k a b))
    (hρ₀ : IsStationaryDist (deleteUndirectedEdge k a b) ρ₀)
    (hxy_ab : (x, y) ≠ (a, b)) (hxy_ba : (x, y) ≠ (b, a)) :
    treeBaseCurrent k a b x y = totalCurrent (deleteUndirectedEdge k a b) ρ₀ x y := by
  classical
  have hyx_ab : (y, x) ≠ (a, b) := fun h ↦ hxy_ba (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
  have hyx_ba : (y, x) ≠ (b, a) := fun h ↦ hxy_ab (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
  rw [kirchhoff_totalCurrent_eq hk₀ hIrr₀ hρ₀ x y, treeBaseCurrent_def,
    totalTreeWeightWithout_eq_deleteEdge, treeCurrentWeight_def, treeCurrentWeightWithout_def,
    treeVertexWeightWithout_eq_deleteEdge, treeVertexWeightWithout_eq_deleteEdge]
  simp only [deleteUndirectedEdge_def, hxy_ab, hxy_ba, hyx_ab, hyx_ba, or_self, ↓reduceIte]; ring

/-- No `a`-rooted spanning in-arborescence can contain an edge leaving `a`: $w^{(a,b)}(a) = 0$. -/
theorem treeVertexWeightWith_self_eq_zero [Fintype V] (k : V → V → ℝ) (a b : V) :
    treeVertexWeightWith k a b a = 0 := by
  classical
  dsimp only [treeVertexWeightWith]
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  obtain ⟨hT_arb, hab⟩ := (Finset.mem_filter.mp hT).2
  exact absurd rfl (hT_arb.1 (a, b) hab)

private lemma isInArborescence_toggle_edge [DecidableEq V] {a b : V}
    {T : Finset (V × V)} (hT : (completeDirectedGraph V).IsInArborescence a T)
    (hba : (b, a) ∈ T) :
    (completeDirectedGraph V).IsInArborescence b (insert (a, b) (T.erase (b, a))) := by
  classical
  let f : V → Option T := fun v ↦
    if hv : v = a then none else some ⟨(hT.2.1 v hv).choose, (hT.2.1 v hv).choose_spec.1.1⟩
  have hfin : Finite V := Finite.of_injective f fun u v huv ↦ by
    by_cases hu : u = a <;> by_cases hv : v = a
    · exact hu.trans hv.symm
    · simp [f, hu, hv] at huv
    · simp [f, hu, hv] at huv
    · simp only [f, hu, hv, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at huv
      rw [← (hT.2.1 u hu).choose_spec.1.2, ← (hT.2.1 v hv).choose_spec.1.2, huv]
  let _ : Fintype V := Fintype.ofFinite V
  let G := completeDirectedGraph V
  let T' := insert (a, b) (T.erase (b, a))
  have hab_not_mem : (a, b) ∉ T.erase (b, a) := fun h ↦
    hT.1 (a, b) (Finset.mem_of_mem_erase h) rfl
  rw [G.isInArborescence_iff_card_and_reaches]
  refine ⟨by { rw [Finset.card_insert_of_notMem hab_not_mem, Finset.card_erase_add_one hba]
               exact hT.card_eq_card_sub_one }, fun v ↦ ?_⟩
  have hv : G.ReachesIn T v a := hT.2.2 v
  induction hv using Relation.ReflTransGen.head_induction_on with
  | refl => exact ReachesIn.single (Finset.mem_insert_self (a, b) _)
  | @head u w huw _ ih =>
    rcases huw with ⟨e, he, rfl, rfl⟩
    by_cases heba : e = (b, a)
    · rw [heba]; exact ReachesIn.refl G T' b
    · exact (ReachesIn.single (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heba, he⟩))).trans ih

/-- Orientation-reversal identity (Appendix A, line 867):
$w^{(b,a)}(a)\,k(a, b) = w^{(a,b)}(b)\,k(b, a)$. -/
theorem treeVertexWeightWith_mul_eq_swap [Fintype V] (k : V → V → ℝ) {a b : V} (hab : a ≠ b) :
    treeVertexWeightWith k b a a * k a b = treeVertexWeightWith k a b b * k b a := by
  classical
  dsimp only [treeVertexWeightWith]; rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_bij (fun T _ ↦ insert (a, b) (T.erase (b, a)))
    (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ hT₂ heq ↦ ?_) (fun T' hT' ↦ ?_) (fun T hT ↦ ?_)
  · obtain ⟨hT_arb, hba⟩ := (Finset.mem_filter.mp hT).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isInArborescence_toggle_edge hT_arb hba, Finset.mem_insert_self _ _⟩
  · obtain ⟨hT₁_arb, hba₁⟩ := (Finset.mem_filter.mp hT₁).2
    obtain ⟨hT₂_arb, hba₂⟩ := (Finset.mem_filter.mp hT₂).2
    have h1 : (insert (a, b) (T₁.erase (b, a))).erase (a, b) = T₁.erase (b, a) :=
      Finset.erase_insert fun h ↦ hT₁_arb.1 (a, b) (Finset.mem_of_mem_erase h) rfl
    have h2 : (insert (a, b) (T₂.erase (b, a))).erase (a, b) = T₂.erase (b, a) :=
      Finset.erase_insert fun h ↦ hT₂_arb.1 (a, b) (Finset.mem_of_mem_erase h) rfl
    rw [← Finset.insert_erase hba₁, ← Finset.insert_erase hba₂, ← h1, ← h2, heq]
  · obtain ⟨hT'_arb, hab'⟩ := (Finset.mem_filter.mp hT').2
    refine ⟨insert (b, a) (T'.erase (a, b)), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isInArborescence_toggle_edge hT'_arb hab', Finset.mem_insert_self _ _⟩, ?_⟩
    have her : (insert (b, a) (T'.erase (a, b))).erase (b, a) = T'.erase (a, b) :=
      Finset.erase_insert fun h ↦ hT'_arb.1 (b, a) (Finset.mem_of_mem_erase h) rfl
    rw [her, Finset.insert_erase hab']
  · obtain ⟨hT_arb, hba⟩ := (Finset.mem_filter.mp hT).2
    have hab_not : (a, b) ∉ T.erase (b, a) := fun h ↦
      hT_arb.1 (a, b) (Finset.mem_of_mem_erase h) rfl
    rw [Finset.prod_insert hab_not, ← Finset.mul_prod_erase T _ hba,
      offDiagWeight_of_ne k hab, offDiagWeight_of_ne k hab.symm]; ring

/-- Spanning-tree current across $\{a, b\}$ (Appendix A, line 867):
$j(a, b) = (w^0(a)k(a, b) - w^0(b)k(b, a))/W$. -/
theorem kirchhoff_totalCurrent_edge_eq [Fintype V]
    {k : V → V → ℝ} {ρ : V → ℝ} {a b : V} (hab : a ≠ b)
    (hk : HasNonnegOffDiag k) (hIrr : IsIrreducibleRate k) (hρ : IsStationaryDist k ρ) :
    totalCurrent k ρ a b =
      (treeVertexWeightWithout k a b a * k a b - treeVertexWeightWithout k a b b * k b a) /
        totalTreeWeight k := by
  rw [kirchhoff_totalCurrent_eq hk hIrr hρ a b, treeCurrentWeight_def,
    treeVertexWeight_eq_without_add_with k a b a, treeVertexWeight_eq_without_add_with k a b b,
    treeVertexWeightWith_self_eq_zero k a b, treeVertexWeightWith_self_eq_zero k b a]
  have hswap := treeVertexWeightWith_mul_eq_swap k hab; congr 1; linarith

/-- Factorization $w^{(a,b)}(u) = k(a, b)\,w^{(a,b)}_{\mathrm{unit}}(u)$. -/
theorem treeVertexWeightWith_eq_mul_unit [Fintype V] (k : V → V → ℝ) {a b : V} (hab : a ≠ b)
    (u : V) : treeVertexWeightWith k a b u = k a b * treeVertexWeightWithUnit k a b u := by
  classical
  dsimp only [treeVertexWeightWithUnit, treeVertexWeightWith]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hab_mem : (a, b) ∈ T := (Finset.mem_filter.mp hT).2.2
  rw [← Finset.mul_prod_erase T _ hab_mem, ← Finset.mul_prod_erase T _ hab_mem,
    offDiagWeight_of_ne k hab, offDiagWeight_of_ne _ hab]
  simp only [setDirectedEdgeWeight, ↓reduceIte, one_mul]; congr 1
  refine Finset.prod_congr rfl fun e he ↦ ?_
  simp [offDiagWeight_def, setDirectedEdgeWeight, (Finset.mem_erase.mp he).1]

private lemma treeVertexWeightWithout_congr_outside [Fintype V] {k₁ k₂ : V → V → ℝ} {a b : V}
    (hcongr : ∀ u v : V, (u, v) ≠ (a, b) → (u, v) ≠ (b, a) → k₁ u v = k₂ u v) (u : V) :
    treeVertexWeightWithout k₁ a b u = treeVertexWeightWithout k₂ a b u := by
  classical
  rw [← treeVertexWeightWithout_eq_deleteEdge, ← treeVertexWeightWithout_eq_deleteEdge]
  have hdel : deleteUndirectedEdge k₁ a b = deleteUndirectedEdge k₂ a b := by
    ext x y; dsimp only [deleteUndirectedEdge]; split_ifs with h
    · rfl
    · push Not at h; exact hcongr x y h.1 h.2
  rw [hdel]

private lemma treeVertexWeightWithUnit_congr_outside [Fintype V] {k₁ k₂ : V → V → ℝ} {a b : V}
    (hcongr : ∀ u v : V, (u, v) ≠ (a, b) → (u, v) ≠ (b, a) → k₁ u v = k₂ u v) (u : V) :
    treeVertexWeightWithUnit k₁ a b u = treeVertexWeightWithUnit k₂ a b u := by
  classical
  dsimp only [treeVertexWeightWithUnit, treeVertexWeightWith]
  refine Finset.sum_congr rfl fun T hT ↦ Finset.prod_congr rfl fun e he ↦ ?_
  obtain ⟨hT_arb, hab_mem⟩ := (Finset.mem_filter.mp hT).2
  by_cases he_ab : e = (a, b)
  · subst he_ab; simp [offDiagWeight_def, setDirectedEdgeWeight]
  · have he_ba : e ≠ (b, a) := fun hba ↦
      not_both_edges_of_isInArborescence hT_arb hab_mem (hba ▸ he)
    simp [offDiagWeight_def, setDirectedEdgeWeight, he_ab, hcongr e.1 e.2 he_ab he_ba]

/-- Replacing $k(a,b)$ by $1$ leaves $\lambda^0(ab, (x,y))$ unchanged when $k(a,b) \ne 0$. -/
theorem treeEdgeSusceptibility_eq_unit [Fintype V] (k : V → V → ℝ) {a b x y : V}
    (hab : a ≠ b) (hkab : k a b ≠ 0) (hxy_ab : (x, y) ≠ (a, b)) (hxy_ba : (x, y) ≠ (b, a)) :
    treeEdgeSusceptibility k a b x y =
      treeEdgeSusceptibility (setDirectedEdgeWeight k a b 1) a b x y := by
  classical
  have hyx_ab : (y, x) ≠ (a, b) := fun h ↦ hxy_ba (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
  have hout : ∀ u v : V, (u, v) ≠ (a, b) → (u, v) ≠ (b, a) →
      k u v = setDirectedEdgeWeight k a b 1 u v := fun u v huv _ ↦ by
    simp [setDirectedEdgeWeight, huv]
  have hw0 := treeVertexWeightWithout_congr_outside hout
  have hw_unit := treeVertexWeightWithUnit_congr_outside hout
  have hbase : treeBaseCurrent k a b x y =
      treeBaseCurrent (setDirectedEdgeWeight k a b 1) a b x y := by
    simp only [treeBaseCurrent_def, treeCurrentWeightWithout_def, totalTreeWeightWithout_def,
      hw0, setDirectedEdgeWeight, hxy_ab, hyx_ab, ↓reduceIte]
  simp only [treeEdgeSusceptibility_def, treeCurrentWeightWith_def, totalTreeWeightWith_def,
    treeVertexWeightWith_eq_mul_unit k hab,
    treeVertexWeightWith_eq_mul_unit (setDirectedEdgeWeight k a b 1) hab,
    hw_unit, hw0, hbase, setDirectedEdgeWeight, hxy_ab, hyx_ab, ↓reduceIte, one_mul,
    ← Finset.mul_sum, mul_assoc]
  rw [show ∀ A B C D : ℝ, (k a b * A - k a b * B) - C * (k a b * D) =
    k a b * ((A - B) - C * D) by intros; ring, mul_div_mul_left _ _ hkab]

/-- Independence of $\lambda^0(ab, (x, y))$ from $k(a, b)$ and $k(b, a)$ (Appendix A, line 812). -/
theorem treeEdgeSusceptibility_congr_outside [Fintype V] {k₁ k₂ : V → V → ℝ} {a b x y : V}
    (hab : a ≠ b) (hk₁ : k₁ a b ≠ 0) (hk₂ : k₂ a b ≠ 0)
    (hxy_ab : (x, y) ≠ (a, b)) (hxy_ba : (x, y) ≠ (b, a))
    (hcongr : ∀ u v : V, (u, v) ≠ (a, b) → (u, v) ≠ (b, a) → k₁ u v = k₂ u v) :
    treeEdgeSusceptibility k₁ a b x y = treeEdgeSusceptibility k₂ a b x y := by
  classical
  have hyx_ab : (y, x) ≠ (a, b) := fun h ↦ hxy_ba (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
  have hyx_ba : (y, x) ≠ (b, a) := fun h ↦ hxy_ab (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
  rw [treeEdgeSusceptibility_eq_unit k₁ hab hk₁ hxy_ab hxy_ba,
    treeEdgeSusceptibility_eq_unit k₂ hab hk₂ hxy_ab hxy_ba]
  have hcongr1 : ∀ u v : V, (u, v) ≠ (a, b) → (u, v) ≠ (b, a) →
      setDirectedEdgeWeight k₁ a b 1 u v = setDirectedEdgeWeight k₂ a b 1 u v :=
    fun u v huv hvu ↦ by simp [setDirectedEdgeWeight, huv, hcongr u v huv hvu]
  have hw0 := treeVertexWeightWithout_congr_outside hcongr1
  have hw1 : ∀ u : V, treeVertexWeightWith (setDirectedEdgeWeight k₁ a b 1) a b u =
      treeVertexWeightWith (setDirectedEdgeWeight k₂ a b 1) a b u := fun u ↦ by
    rw [treeVertexWeightWith_eq_mul_unit _ hab, treeVertexWeightWith_eq_mul_unit _ hab]
    simp only [setDirectedEdgeWeight, ↓reduceIte]
    exact congrArg (1 * ·) (treeVertexWeightWithUnit_congr_outside hcongr1 u)
  simp only [treeEdgeSusceptibility_def, treeCurrentWeightWith_def, totalTreeWeightWith_def,
    treeBaseCurrent_def, treeCurrentWeightWithout_def, totalTreeWeightWithout_def,
    hw0, hw1, setDirectedEdgeWeight, hxy_ab, hyx_ab, ↓reduceIte, hcongr x y hxy_ab hxy_ba,
    hcongr y x hyx_ab hyx_ba]

/-- Equality between the spanning-tree susceptibility and the first-passage
susceptibility `edgeSusceptibility`. -/
theorem treeEdgeSusceptibility_eq_edgeSusceptibility [Fintype V]
    {k : V → V → ℝ} {ρ₀ : V → ℝ} {τ₀ : V → V → ℝ} {a b x y : V}
    (hab : a ≠ b) (hkab : k a b ≠ 0)
    (hk₀ : HasNonnegOffDiag (deleteUndirectedEdge k a b))
    (hIrr₀ : IsIrreducibleRate (deleteUndirectedEdge k a b))
    (hρ₀ : IsStationaryDist (deleteUndirectedEdge k a b) ρ₀)
    (hτ₀ : IsMeanFirstPassageTime (deleteUndirectedEdge k a b) τ₀)
    (hxy_ab : (x, y) ≠ (a, b)) (hxy_ba : (x, y) ≠ (b, a)) :
    treeEdgeSusceptibility k a b x y =
      edgeSusceptibility (deleteUndirectedEdge k a b) ρ₀ τ₀ a b x y := by
  classical
  let k₀ := deleteUndirectedEdge k a b
  let k' := setDirectedEdgeWeight k₀ a b 1
  have hk'_nonneg : HasNonnegOffDiag k' := by
    intro u v huv; dsimp only [k', setDirectedEdgeWeight]; split_ifs
    · exact zero_le_one
    · exact hk₀ huv
  have hIrr' : IsIrreducibleRate k' := hIrr₀.mono fun u v ↦ by
    by_cases huv : (u, v) = (a, b)
    · simp [k', k₀, setDirectedEdgeWeight, deleteUndirectedEdge, huv]
    · simp [k', k₀, setDirectedEdgeWeight, huv]
  let ρ' : V → ℝ := fun u ↦ treeVertexWeight k' u / totalTreeWeight k'
  have hρ' : IsStationaryDist k' ρ' := kirchhoff_isStationaryDist hk'_nonneg hIrr'
  have hk'_ab : k' a b = 1 := by simp [k', setDirectedEdgeWeight]
  have hk'_ba : k' b a = 0 := by
    simp [k', k₀, setDirectedEdgeWeight, deleteUndirectedEdge, hab.symm]
  have hk'_out : ∀ u v : V, (u, v) ≠ (a, b) → (u, v) ≠ (b, a) → k' u v = k₀ u v :=
    fun u v huv _ ↦ by simp [k', setDirectedEdgeWeight, huv]
  have hcongr_k : ∀ u v : V, (u, v) ≠ (a, b) → (u, v) ≠ (b, a) → k u v = k' u v :=
    fun u v huv hvu ↦ by simp [k', k₀, setDirectedEdgeWeight, deleteUndirectedEdge, huv, hvu]
  rw [treeEdgeSusceptibility_congr_outside hab hkab (by simp [hk'_ab]) hxy_ab hxy_ba hcongr_k]
  have hw_ba : ∀ u : V, treeVertexWeightWith k' b a u = 0 := fun u ↦ by
    rw [treeVertexWeightWith_eq_mul_unit k' hab.symm u, hk'_ba, zero_mul]
  have hdel : deleteUndirectedEdge k' a b = k₀ := by
    ext p q; dsimp only [deleteUndirectedEdge, k', k₀, setDirectedEdgeWeight]
    split_ifs <;> simp_all
  have hw0_eq : ∀ u : V, treeVertexWeightWithout k' a b u = treeVertexWeight k₀ u := fun u ↦ by
    rw [← treeVertexWeightWithout_eq_deleteEdge, hdel]
  have hW0_eq : totalTreeWeightWithout k' a b = totalTreeWeight k₀ := by
    simp [totalTreeWeightWithout_def, totalTreeWeight_def, hw0_eq]
  have hW'_pos : 0 < totalTreeWeight k' :=
    totalTreeWeight_pos_of_isIrreducibleRate hk'_nonneg hIrr'
  have hj_ab : totalCurrent k' ρ' a b = treeVertexWeight k₀ a / totalTreeWeight k' := by
    rw [kirchhoff_totalCurrent_edge_eq hab hk'_nonneg hIrr' hρ', hk'_ab, hk'_ba, hw0_eq a]; ring
  have hj_ab_ne : totalCurrent k' ρ' a b ≠ 0 := by
    rw [hj_ab]
    exact div_ne_zero (treeVertexWeight_pos_of_isIrreducibleRate hk₀ hIrr₀ a).ne' hW'_pos.ne'
  have hbase_eq : treeBaseCurrent k' a b x y = totalCurrent k₀ ρ₀ x y := by
    have hb := treeBaseCurrent_eq_totalCurrent_deleteEdge (by rwa [hdel]) (by rwa [hdel])
      (by rwa [hdel]) hxy_ab hxy_ba
    rwa [hdel] at hb
  have hj_xy : totalCurrent k' ρ' x y =
      treeBaseCurrent k' a b x y +
        treeEdgeSusceptibility k' a b x y * totalCurrent k' ρ' a b := by
    rw [kirchhoff_totalCurrent_eq hk'_nonneg hIrr' hρ' x y,
      treeCurrentWeight_eq_without_add_with k' a b x y,
      show treeCurrentWeightWith k' b a x y = 0 by simp [treeCurrentWeightWith_def, hw_ba],
      add_zero, treeEdgeSusceptibility_def, hk'_ab, one_mul, hw0_eq a, hj_ab]
    have hW'_split : totalTreeWeight k' =
        totalTreeWeightWithout k' a b + totalTreeWeightWith k' a b := by
      rw [totalTreeWeight_eq_without_add_with k' a b,
        show totalTreeWeightWith k' b a = 0 by simp [totalTreeWeightWith_def, hw_ba], add_zero]
    have hW0_pos : 0 < totalTreeWeightWithout k' a b := by
      rw [hW0_eq]; exact totalTreeWeight_pos_of_isIrreducibleRate hk₀ hIrr₀
    have hw0a_pos : 0 < treeVertexWeight k₀ a :=
      treeVertexWeight_pos_of_isIrreducibleRate hk₀ hIrr₀ a
    rw [treeBaseCurrent_def] at hbase_eq ⊢
    field_simp [hW'_pos.ne', hW0_pos.ne', hw0a_pos.ne']; rw [hW'_split]; ring
  have hmut := mutual_linearity_single_edge hab (by simp [k₀, deleteUndirectedEdge])
    (by simp [k₀, deleteUndirectedEdge]) hk'_out hρ₀ hρ' hτ₀ hxy_ab hxy_ba
  rw [hj_xy, hbase_eq] at hmut
  exact mul_right_cancel₀ hj_ab_ne (add_left_cancel hmut)

/-- Antisymmetry $\lambda^0(ab, (x, y)) = -\lambda^0(ba, (x, y))$ (Appendix A, line 816). -/
theorem treeEdgeSusceptibility_antisymm [Fintype V]
    {k : V → V → ℝ} {a b x y : V} (hab : a ≠ b) (hkab : k a b ≠ 0) (hkba : k b a ≠ 0)
    (hk₀ : HasNonnegOffDiag (deleteUndirectedEdge k a b))
    (hIrr₀ : IsIrreducibleRate (deleteUndirectedEdge k a b))
    (hxy_ab : (x, y) ≠ (a, b)) (hxy_ba : (x, y) ≠ (b, a)) :
    treeEdgeSusceptibility k a b x y = -treeEdgeSusceptibility k b a x y := by
  obtain ⟨ρ₀, hρ₀, _⟩ := existsUnique_isStationaryDist_of_isIrreducibleRate hk₀ hIrr₀
  obtain ⟨τ₀, hτ₀, _⟩ := existsUnique_isMeanFirstPassageTime_of_isIrreducibleRate hk₀ hIrr₀ hρ₀
  rw [treeEdgeSusceptibility_eq_edgeSusceptibility hab hkab hk₀ hIrr₀ hρ₀ hτ₀ hxy_ab hxy_ba,
    treeEdgeSusceptibility_eq_edgeSusceptibility hab.symm hkba
      (by rwa [deleteUndirectedEdge_comm]) (by rwa [deleteUndirectedEdge_comm])
      (by rwa [deleteUndirectedEdge_comm]) (by rwa [deleteUndirectedEdge_comm]) hxy_ba hxy_ab,
    deleteUndirectedEdge_comm k b a, edgeSusceptibility_antisymm_edge]

/-- Spanning-tree affine current-current relation: for every edge
$(x, y) \notin \{(a, b), (b, a)\}$, $j(x, y) = j^0(x, y) + \lambda^0(ab, (x, y))\,j(a, b)$. -/
theorem kirchhoff_affine_current_relation [Fintype V]
    {k : V → V → ℝ} {ρ : V → ℝ} {a b x y : V}
    (hab : a ≠ b) (hk : HasNonnegOffDiag k) (hkab : k a b ≠ 0)
    (hIrr₀ : IsIrreducibleRate (deleteUndirectedEdge k a b))
    (hρ : IsStationaryDist k ρ)
    (hxy_ab : (x, y) ≠ (a, b)) (hxy_ba : (x, y) ≠ (b, a)) :
    totalCurrent k ρ x y =
      treeBaseCurrent k a b x y + treeEdgeSusceptibility k a b x y * totalCurrent k ρ a b := by
  let k₀ := deleteUndirectedEdge k a b
  have hk₀ : HasNonnegOffDiag k₀ := deleteUndirectedEdge_hasNonnegOffDiag hk a b
  obtain ⟨ρ₀, hρ₀, _⟩ := existsUnique_isStationaryDist_of_isIrreducibleRate hk₀ hIrr₀
  obtain ⟨τ₀, hτ₀, _⟩ := existsUnique_isMeanFirstPassageTime_of_isIrreducibleRate hk₀ hIrr₀ hρ₀
  rw [mutual_linearity_single_edge hab (by simp [k₀, deleteUndirectedEdge])
      (by simp [k₀, deleteUndirectedEdge])
      (fun u v huv hvu ↦ by simp [k₀, deleteUndirectedEdge, huv, hvu]) hρ₀ hρ hτ₀ hxy_ab hxy_ba,
    treeBaseCurrent_eq_totalCurrent_deleteEdge hk₀ hIrr₀ hρ₀ hxy_ab hxy_ba,
    treeEdgeSusceptibility_eq_edgeSusceptibility hab hkab hk₀ hIrr₀ hρ₀ hτ₀ hxy_ab hxy_ba]

end TreeDecomposition

/-! ### 3. Example A.1: Two Loops Connected via One Bridge Edge -/

section DoubleLoopsExample

/-- Transition rate matrix on `Fin 6` (`0 ↦ x, 1 ↦ y, 2 ↦ z, 3 ↦ a, 4 ↦ b, 5 ↦ c`) for the
two-triangle bowtie network in Figure `\ref{ex}` (`fig/doubleloops.jpg`). -/
@[expose] def doubleLoopsRate
    (k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba k_bc k_cb k_ca k_ac : ℝ)
    (u v : Fin 6) : ℝ :=
  match u.val, v.val with
  | 0, 1 => k_xy | 1, 0 => k_yx | 1, 2 => k_yz | 2, 1 => k_zy | 2, 0 => k_zx
  | 0, 2 => k_xz | 0, 3 => k_xa | 3, 0 => k_ax | 3, 4 => k_ab | 4, 3 => k_ba
  | 4, 5 => k_bc | 5, 4 => k_cb | 5, 3 => k_ca | 3, 5 => k_ac | _, _ => 0

private def det5Minor (L : Matrix (Fin 6) (Fin 6) ℝ) (r : Fin 6) : ℝ :=
  let M := L.submatrix r.succAbove r.succAbove
  ∑ i : Fin 5, (-1 : ℝ) ^ i.val * M i 0 *
    ∑ j : Fin 4, (-1 : ℝ) ^ j.val * (M.submatrix i.succAbove Fin.succ) j 0 *
      ((M.submatrix i.succAbove Fin.succ).submatrix j.succAbove Fin.succ).det

private lemma treeVertexWeight_fin6_eq_det (k : Fin 6 → Fin 6 → ℝ) (r : Fin 6) :
    treeVertexWeight k r =
      det5Minor ((completeDirectedGraph (Fin 6)).outLaplacianMatrix (offDiagWeight k)) r := by
  rw [treeVertexWeight_def, ← det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum, det5Minor]
  let e : Fin 5 ≃ {v : Fin 6 // v ≠ r} :=
    Equiv.ofBijective (fun i ↦ ⟨r.succAbove i, r.succAbove_ne i⟩)
      ⟨fun i j h ↦ r.succAbove_right_injective (Subtype.mk.inj h),
       fun ⟨v, hv⟩ ↦ by obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hv; exact ⟨i, rfl⟩⟩
  have hsub : (((completeDirectedGraph (Fin 6)).outLaplacianMatrix (offDiagWeight k)).submatrix
      (fun x : {v : Fin 6 // v ≠ r} ↦ x.1) (fun x : {v : Fin 6 // v ≠ r} ↦ x.1)).submatrix e e =
      ((completeDirectedGraph (Fin 6)).outLaplacianMatrix (offDiagWeight k)).submatrix
        r.succAbove r.succAbove := by ext i j; rfl
  conv_rhs => rw [← hsub]
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.det_succ_column_zero, Finset.mul_sum]

private lemma treeVertexWeightWith_eq_mul_diff {V : Type*} [Fintype V] (k : V → V → ℝ)
    {a b : V} (hab : a ≠ b) (u : V) :
    treeVertexWeightWith k a b u = k a b *
      (treeVertexWeight (setDirectedEdgeWeight (deleteUndirectedEdge k a b) a b 1) u -
        treeVertexWeight (deleteUndirectedEdge k a b) u) := by
  classical
  let k₀ := deleteUndirectedEdge k a b
  let k' := setDirectedEdgeWeight k₀ a b 1
  have hk'_ba : k' b a = 0 := by
    simp [k', k₀, setDirectedEdgeWeight, deleteUndirectedEdge, hab.symm]
  have hpart := treeVertexWeight_eq_without_add_with k' a b u
  have hw_ba : treeVertexWeightWith k' b a u = 0 := by
    rw [treeVertexWeightWith_eq_mul_unit k' hab.symm u, hk'_ba, zero_mul]
  have hdel : deleteUndirectedEdge k' a b = k₀ := by
    ext p q; dsimp only [deleteUndirectedEdge, k', k₀, setDirectedEdgeWeight]
    split_ifs <;> simp_all
  have hw0 : treeVertexWeightWithout k' a b u = treeVertexWeight k₀ u := by
    rw [← treeVertexWeightWithout_eq_deleteEdge, hdel]
  have hset : setDirectedEdgeWeight k' a b 1 = k' := by
    ext p q; dsimp only [setDirectedEdgeWeight, k']; split_ifs <;> rfl
  have hw_unit : treeVertexWeightWithUnit k a b u = treeVertexWeightWith k' a b u := by
    have hcongr : ∀ p q : V, (p, q) ≠ (a, b) → (p, q) ≠ (b, a) → k p q = k' p q :=
      fun p q hpq hqp ↦ by simp [k', k₀, setDirectedEdgeWeight, deleteUndirectedEdge, hpq, hqp]
    rw [treeVertexWeightWithUnit_congr_outside hcongr u]
    dsimp only [treeVertexWeightWithUnit]; rw [hset]
  rw [treeVertexWeightWith_eq_mul_unit k hab u, hw_unit]
  congr 1; dsimp only [k', k₀] at hpart hw_ba hw0; linarith

private def mat6Of (r00 r01 r02 r03 r10 r11 r12 r20 r21 r22
    r30 r33 r34 r35 r44 r45 r53 r54 r55 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun u v ↦ match u.val, v.val with
  | 0, 0 => r00 | 0, 1 => r01 | 0, 2 => r02 | 0, 3 => r03
  | 1, 0 => r10 | 1, 1 => r11 | 1, 2 => r12
  | 2, 0 => r20 | 2, 1 => r21 | 2, 2 => r22
  | 3, 0 => r30 | 3, 3 => r33 | 3, 4 => r34 | 3, 5 => r35
  | 4, 4 => r44 | 4, 5 => r45
  | 5, 3 => r53 | 5, 4 => r54 | 5, 5 => r55 | _, _ => 0

private lemma det_mat6_0 (r00 r01 r02 r03 r10 r11 r12 r20 r21 r22
    r30 r33 r34 r35 r44 r45 r53 r54 r55 : ℝ) :
    det5Minor (mat6Of r00 r01 r02 r03 r10 r11 r12 r20 r21 r22
      r30 r33 r34 r35 r44 r45 r53 r54 r55) 0 = (r11 * r22 - r12 * r21) *
      (r33 * r44 * r55 - r33 * r45 * r54 + r34 * r45 * r53 - r35 * r44 * r53) := by
  simp only [det5Minor, Fin.sum_univ_five, Fin.sum_univ_four, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove,
    Fin.lt_def]; norm_num [mat6Of]; ring

private lemma det_mat6_1 (r00 r01 r02 r03 r10 r11 r12 r20 r21 r22
    r30 r33 r34 r35 r44 r45 r53 r54 r55 : ℝ) :
    det5Minor (mat6Of r00 r01 r02 r03 r10 r11 r12 r20 r21 r22
      r30 r33 r34 r35 r44 r45 r53 r54 r55) 1 =
      ((r00 * r22 - r02 * r20) * r33 - r03 * r22 * r30) * (r44 * r55 - r45 * r54) +
      (r00 * r22 - r02 * r20) * (r34 * r45 * r53 - r35 * r44 * r53) := by
  simp only [det5Minor, Fin.sum_univ_five, Fin.sum_univ_four, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove,
    Fin.lt_def]; norm_num [mat6Of]; ring

private lemma det_mat6_2 (r00 r01 r02 r03 r10 r11 r12 r20 r21 r22
    r30 r33 r34 r35 r44 r45 r53 r54 r55 : ℝ) :
    det5Minor (mat6Of r00 r01 r02 r03 r10 r11 r12 r20 r21 r22
      r30 r33 r34 r35 r44 r45 r53 r54 r55) 2 =
      ((r00 * r11 - r01 * r10) * r33 - r03 * r11 * r30) * (r44 * r55 - r45 * r54) +
      (r00 * r11 - r01 * r10) * (r34 * r45 * r53 - r35 * r44 * r53) := by
  simp only [det5Minor, Fin.sum_univ_five, Fin.sum_univ_four, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove,
    Fin.lt_def]; norm_num [mat6Of]; ring

private lemma det_mat6_3 (r00 r01 r02 r03 r10 r11 r12 r20 r21 r22
    r30 r33 r34 r35 r44 r45 r53 r54 r55 : ℝ) :
    det5Minor (mat6Of r00 r01 r02 r03 r10 r11 r12 r20 r21 r22
      r30 r33 r34 r35 r44 r45 r53 r54 r55) 3 =
      (r00 * (r11 * r22 - r12 * r21) - r01 * (r10 * r22 - r12 * r20) +
      r02 * (r10 * r21 - r11 * r20)) * (r44 * r55 - r45 * r54) := by
  simp only [det5Minor, Fin.sum_univ_five, Fin.sum_univ_four, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove,
    Fin.lt_def]; norm_num [mat6Of]; ring

private lemma det_mat6_4 (r00 r01 r02 r03 r10 r11 r12 r20 r21 r22
    r30 r33 r34 r35 r44 r45 r53 r54 r55 : ℝ) :
    det5Minor (mat6Of r00 r01 r02 r03 r10 r11 r12 r20 r21 r22
      r30 r33 r34 r35 r44 r45 r53 r54 r55) 4 =
      (r00 * (r11 * r22 - r12 * r21) - r01 * (r10 * r22 - r12 * r20) +
      r02 * (r10 * r21 - r11 * r20)) * (r33 * r55 - r35 * r53) -
      (r11 * r22 - r12 * r21) * r03 * r30 * r55 := by
  simp only [det5Minor, Fin.sum_univ_five, Fin.sum_univ_four, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove,
    Fin.lt_def]; norm_num [mat6Of]; ring

private lemma det_mat6_5 (r00 r01 r02 r03 r10 r11 r12 r20 r21 r22
    r30 r33 r34 r35 r44 r45 r53 r54 r55 : ℝ) :
    det5Minor (mat6Of r00 r01 r02 r03 r10 r11 r12 r20 r21 r22
      r30 r33 r34 r35 r44 r45 r53 r54 r55) 5 =
      (r00 * (r11 * r22 - r12 * r21) - r01 * (r10 * r22 - r12 * r20) +
      r02 * (r10 * r21 - r11 * r20)) * (r33 * r44) -
      (r11 * r22 - r12 * r21) * r03 * r30 * r44 := by
  simp only [det5Minor, Fin.sum_univ_five, Fin.sum_univ_four, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove,
    Fin.lt_def]; norm_num [mat6Of]; ring

private abbrev dlRate
    (k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba k_bc k_cb k_ca k_ac : ℝ) :=
  doubleLoopsRate k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba k_bc k_cb k_ca k_ac

private lemma lap_doubleLoops_k0
    (k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba k_bc k_cb k_ca k_ac : ℝ) :
    (completeDirectedGraph (Fin 6)).outLaplacianMatrix (offDiagWeight (deleteUndirectedEdge
      (dlRate k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba k_bc k_cb k_ca k_ac) 3 4)) =
      mat6Of (k_xy + k_xz + k_xa) (-k_xy) (-k_xz) (-k_xa)
        (-k_yx) (k_yx + k_yz) (-k_yz) (-k_zx) (-k_zy) (k_zy + k_zx)
        (-k_ax) (k_ax + k_ac) 0 (-k_ac) k_bc (-k_bc) (-k_ca) (-k_cb) (k_cb + k_ca) := by
  ext u v; rw [outLaplacianMatrix_completeDirectedGraph_apply]
  fin_cases u <;> fin_cases v <;>
    simp [Fin.sum_univ_six, deleteUndirectedEdge, doubleLoopsRate, mat6Of, offDiagWeight] <;> ring

private lemma lap_doubleLoops_kunit
    (k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba k_bc k_cb k_ca k_ac : ℝ) :
    (completeDirectedGraph (Fin 6)).outLaplacianMatrix (offDiagWeight (setDirectedEdgeWeight
      (deleteUndirectedEdge (dlRate k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba
        k_bc k_cb k_ca k_ac) 3 4) 3 4 1)) =
      mat6Of (k_xy + k_xz + k_xa) (-k_xy) (-k_xz) (-k_xa)
        (-k_yx) (k_yx + k_yz) (-k_yz) (-k_zx) (-k_zy) (k_zy + k_zx)
        (-k_ax) (k_ax + 1 + k_ac) (-1) (-k_ac) k_bc (-k_bc) (-k_ca) (-k_cb) (k_cb + k_ca) := by
  ext u v; rw [outLaplacianMatrix_completeDirectedGraph_apply]
  fin_cases u <;> fin_cases v <;>
    simp [Fin.sum_univ_six, setDirectedEdgeWeight, deleteUndirectedEdge, doubleLoopsRate, mat6Of,
      offDiagWeight] <;> ring

private lemma doubleLoops_w0_013
    (k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba k_bc k_cb k_ca k_ac : ℝ) :
    let k := dlRate k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba k_bc k_cb k_ca k_ac
    treeVertexWeightWithout k 3 4 0 =
      (k_zy * k_yx + k_yx * k_zx + k_yz * k_zx) * k_ax * k_bc * k_ca ∧
    treeVertexWeightWithout k 3 4 1 =
      (k_zx * k_xy + k_xy * k_zy + k_xz * k_zy) * k_ax * k_bc * k_ca ∧
    treeVertexWeightWithout k 3 4 3 =
      (k_zy * k_yx + k_yx * k_zx + k_yz * k_zx) * k_xa * k_bc * k_ca := by
  intro k; refine ⟨?_, ?_, ?_⟩
  · rw [← treeVertexWeightWithout_eq_deleteEdge, treeVertexWeight_fin6_eq_det,
      lap_doubleLoops_k0, det_mat6_0]; ring
  · rw [← treeVertexWeightWithout_eq_deleteEdge, treeVertexWeight_fin6_eq_det,
      lap_doubleLoops_k0, det_mat6_1]; ring
  · rw [← treeVertexWeightWithout_eq_deleteEdge, treeVertexWeight_fin6_eq_det,
      lap_doubleLoops_k0, det_mat6_3]; ring

private lemma doubleLoops_wab_all
    (k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba k_bc k_cb k_ca k_ac : ℝ) :
    let k := dlRate k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba k_bc k_cb k_ca k_ac
    treeVertexWeightWith k 3 4 0 = 0 ∧ treeVertexWeightWith k 3 4 1 = 0 ∧
    treeVertexWeightWith k 3 4 2 = 0 ∧
    treeVertexWeightWith k 3 4 4 =
      (k_zy * k_yx + k_yx * k_zx + k_yz * k_zx) * k_xa * k_ab * (k_cb + k_ca) ∧
    treeVertexWeightWith k 3 4 5 =
      (k_zy * k_yx + k_yx * k_zx + k_yz * k_zx) * k_xa * k_ab * k_bc := by
  intro k
  have hstep (r : Fin 6) : treeVertexWeightWith k 3 4 r = k_ab *
      (det5Minor (mat6Of (k_xy + k_xz + k_xa) (-k_xy) (-k_xz) (-k_xa)
        (-k_yx) (k_yx + k_yz) (-k_yz) (-k_zx) (-k_zy) (k_zy + k_zx)
        (-k_ax) (k_ax + 1 + k_ac) (-1) (-k_ac) k_bc (-k_bc) (-k_ca) (-k_cb) (k_cb + k_ca)) r -
      det5Minor (mat6Of (k_xy + k_xz + k_xa) (-k_xy) (-k_xz) (-k_xa)
        (-k_yx) (k_yx + k_yz) (-k_yz) (-k_zx) (-k_zy) (k_zy + k_zx)
        (-k_ax) (k_ax + k_ac) 0 (-k_ac) k_bc (-k_bc) (-k_ca) (-k_cb) (k_cb + k_ca)) r) := by
    rw [treeVertexWeightWith_eq_mul_diff _ (by decide), treeVertexWeight_fin6_eq_det,
      treeVertexWeight_fin6_eq_det, lap_doubleLoops_kunit, lap_doubleLoops_k0]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep, det_mat6_0, det_mat6_0]; ring
  · rw [hstep, det_mat6_1, det_mat6_1]; ring
  · rw [hstep, det_mat6_2, det_mat6_2]; ring
  · rw [hstep, det_mat6_4, det_mat6_4]; ring
  · rw [hstep, det_mat6_5, det_mat6_5]; ring

/-- Example A.1 (`\label{ex}`, line 848):
$w^0(j_{xy}) = [k_{xy}k_{yz}k_{zx} - k_{yx}k_{xz}k_{zy}]k_{bc}k_{ca}k_{ax}$. -/
theorem doubleLoops_treeCurrentWeightWithout_xy
    (k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba k_bc k_cb k_ca k_ac : ℝ) :
    treeCurrentWeightWithout (doubleLoopsRate k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax
      k_ab k_ba k_bc k_cb k_ca k_ac) 3 4 0 1 =
      (k_xy * k_yz * k_zx - k_yx * k_xz * k_zy) * k_bc * k_ca * k_ax := by
  obtain ⟨h0, h1, _⟩ := doubleLoops_w0_013 k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba
    k_bc k_cb k_ca k_ac
  rw [treeCurrentWeightWithout_def, h0, h1]; simp [doubleLoopsRate]; ring

/-- Example A.1 (`\label{ex}`, line 849): $w^{(a,b)}(j_{xy}) = 0$. -/
theorem doubleLoops_treeCurrentWeightWith_ab_xy
    (k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba k_bc k_cb k_ca k_ac : ℝ) :
    treeCurrentWeightWith (doubleLoopsRate k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax
      k_ab k_ba k_bc k_cb k_ca k_ac) 3 4 0 1 = 0 := by
  obtain ⟨h0, h1, _⟩ := doubleLoops_wab_all k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba
    k_bc k_cb k_ca k_ac
  rw [treeCurrentWeightWith_def, h0, h1]; ring

/-- Example A.1 (`\label{ex}`, line 850):
$w^0(x) = [k_{zy}k_{yx} + k_{yx}k_{zx} + k_{yz}k_{zx}]k_{ax}k_{bc}k_{ca}$. -/
theorem doubleLoops_treeVertexWeightWithout_x
    (k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba k_bc k_cb k_ca k_ac : ℝ) :
    treeVertexWeightWithout (doubleLoopsRate k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax
      k_ab k_ba k_bc k_cb k_ca k_ac) 3 4 0 =
      (k_zy * k_yx + k_yx * k_zx + k_yz * k_zx) * k_ax * k_bc * k_ca :=
  (doubleLoops_w0_013 k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba k_bc k_cb k_ca k_ac).1

/-- Example A.1 (`\label{ex}`, line 851):
$W^{(a,b)} = [k_{zy}k_{yx} + k_{yx}k_{zx} + k_{yz}k_{zx}]k_{xa}k_{ab}(k_{cb} + k_{ca} + k_{bc})$. -/
theorem doubleLoops_totalTreeWeightWith_ab
    (k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba k_bc k_cb k_ca k_ac : ℝ) :
    totalTreeWeightWith (doubleLoopsRate k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax
      k_ab k_ba k_bc k_cb k_ca k_ac) 3 4 =
      (k_zy * k_yx + k_yx * k_zx + k_yz * k_zx) * k_xa * k_ab * (k_cb + k_ca + k_bc) := by
  obtain ⟨h0, h1, h2, h4, h5⟩ := doubleLoops_wab_all k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab
    k_ba k_bc k_cb k_ca k_ac
  rw [totalTreeWeightWith_def, Fin.sum_univ_six, h0, h1, h2, treeVertexWeightWith_self_eq_zero,
    h4, h5]; ring

/-- Example A.1 (`\label{ex}`, line 855):
$j^0(x, y) = [k_{xy}k_{yz}k_{zx} - k_{yx}k_{xz}k_{zy}]k_{bc}k_{ca}k_{ax} / W^0$. -/
theorem doubleLoops_treeBaseCurrent_xy
    (k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba k_bc k_cb k_ca k_ac : ℝ) :
    treeBaseCurrent (doubleLoopsRate k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax
      k_ab k_ba k_bc k_cb k_ca k_ac) 3 4 0 1 =
      ((k_xy * k_yz * k_zx - k_yx * k_xz * k_zy) * k_bc * k_ca * k_ax) /
        totalTreeWeightWithout (doubleLoopsRate k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax
          k_ab k_ba k_bc k_cb k_ca k_ac) 3 4 := by
  rw [treeBaseCurrent_def, doubleLoops_treeCurrentWeightWithout_xy]

/-- Example A.1 (`\label{ex}`, line 856):
$\lambda^0(ab, (x, y)) =
-k_{ax}(k_{bc} + k_{ca} + k_{cb})(k_{yz}k_{zx}k_{xy} - k_{yx}k_{zy}k_{xz}) / W^0$. -/
theorem doubleLoops_treeEdgeSusceptibility_ab_xy
    {k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba k_bc k_cb k_ca k_ac : ℝ}
    (hS : k_zy * k_yx + k_yx * k_zx + k_yz * k_zx ≠ 0)
    (hxa : k_xa ≠ 0) (hab : k_ab ≠ 0) (hbc : k_bc ≠ 0) (hca : k_ca ≠ 0)
    (hW0 : totalTreeWeightWithout (doubleLoopsRate k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax
      k_ab k_ba k_bc k_cb k_ca k_ac) 3 4 ≠ 0) :
    treeEdgeSusceptibility (doubleLoopsRate k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax
      k_ab k_ba k_bc k_cb k_ca k_ac) 3 4 0 1 =
      -(k_ax * (k_bc + k_ca + k_cb) * (k_yz * k_zx * k_xy - k_yx * k_zy * k_xz)) /
        totalTreeWeightWithout (doubleLoopsRate k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax
          k_ab k_ba k_bc k_cb k_ca k_ac) 3 4 := by
  have hw3 := (doubleLoops_w0_013 k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba
    k_bc k_cb k_ca k_ac).2.2
  have hk34 : doubleLoopsRate k_xy k_yx k_yz k_zy k_zx k_xz k_xa k_ax k_ab k_ba
      k_bc k_cb k_ca k_ac 3 4 = k_ab := rfl
  rw [treeEdgeSusceptibility_def, doubleLoops_treeCurrentWeightWith_ab_xy,
    doubleLoops_treeBaseCurrent_xy, doubleLoops_totalTreeWeightWith_ab, hw3, hk34]
  have hden : k_ab * ((k_zy * k_yx + k_yx * k_zx + k_yz * k_zx) * k_xa * k_bc * k_ca) ≠ 0 :=
    mul_ne_zero hab (mul_ne_zero (mul_ne_zero (mul_ne_zero hS hxa) hbc) hca)
  rw [zero_sub, neg_div, div_mul_eq_mul_div, div_div, ← neg_div,
    div_eq_div_iff (mul_ne_zero hW0 hden) hW0]; ring

end DoubleLoopsExample

end Papers.arxiv_2412_05019
