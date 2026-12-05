module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Keller, Anna Muranova, "Recurrence
   and transience for non-Archimedean and directed graphs", arXiv:2406.17344,
   https://arxiv.org/abs/2406.17344, DOI: https://doi.org/10.1002/mana.70040. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17344.NormalizedCapacityReciprocal

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Characterization of Recurrence and Transience via Normalized Capacity Reciprocals

Green-series upper bounds by `greenFin` and `greenLim`, induced symmetric real graph `β` and
Green's function `Γ_C` on an essential component, equality `G(a) = Γ_C(a, a)`, and recurrence /
transience characterizations for essential and strongly connected components (`main.tex`,
`arXiv:2406.17344`, Section 5, lines 1011–1145:
Theorem 5.1).

## Formalization Notes

None.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2406_17344

/-! ### Green-series upper bounds and general transience criterion -/
section GreenSeriesBounds
variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem restrictNormWeightPow_le_normWeightPow {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (U : Set V) (n : ℕ) (x y : U) :
    restrictNormWeightPow b U n x y ≤ normWeightPow b n x.1 y.1 := by
  induction n generalizing x with
  | zero =>
    rcases eq_or_ne x y with rfl | hne
    · simp
    · simp [restrictNormWeightPow_zero_of_ne b U hne,
        normWeightPow_zero_of_ne b (fun h ↦ hne (Subtype.ext h))]
  | succ n ih =>
    have hfinV :
        Function.HasFiniteSupport (fun w : V ↦ normWeight b x.1 w * normWeightPow b n w y) :=
      (hasFiniteSupport_normWeight hb hlf x.1).subset fun _ hz ↦ left_ne_zero_of_mul hz
    have hfinU : Function.HasFiniteSupport
        (fun z : U ↦ normWeight b x.1 z.1 * normWeightPow b n z.1 y.1) :=
      hfinV.preimage Subtype.coe_injective.injOn
    have hfinR : Function.HasFiniteSupport
        (fun z : U ↦ normWeight b x.1 z.1 * restrictNormWeightPow b U n z y) :=
      (hasFiniteSupport_normWeight hb hlf x.1).preimage Subtype.coe_injective.injOn |>.subset
        fun _ hz ↦ left_ne_zero_of_mul hz
    rw [restrictNormWeightPow_succ, normWeightPow_succ]
    refine (finsum_le_finsum hfinR hfinU fun z ↦
      mul_le_mul_of_nonneg_left (ih z) (normWeight_nonneg hb x.1 z.1)).trans ?_
    rw [finsum_set_coe_eq_finsum_mem U (f := fun w ↦ normWeight b x.1 w * normWeightPow b n w y.1),
      finsum_mem_def]
    refine finsum_le_finsum (hfinV.subset fun w hw ↦ by
      rw [Function.mem_support] at hw ⊢; exact fun h0 ↦ hw (by simp [h0])) hfinV fun w ↦ ?_
    by_cases hw : w ∈ U
    · simp [Set.indicator_of_mem hw]
    · simp [Set.indicator_of_notMem hw,
        mul_nonneg (normWeight_nonneg hb x.1 w) (normWeightPow_nonneg hb n w y.1)]

private theorem sum_range_restrictNormWeightPow_le_inv [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kset : Set V} (hK : Kset.Finite) (hne : Kset ≠ Set.univ)
    (a x : Kset) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), restrictNormWeightPow b Kset n x a ≤
      (restrictLaplacianLinearEquiv hg hK hne).symm (by classical exact Pi.single a 1) x := by
  classical
  let L := restrictLaplacianLinearEquiv hg hK hne
  let P := restrictTransOp b Kset; let ea : Kset → K := Pi.single a 1
  have hstep : ∀ k : ℕ, L ((P^[k]) ea) = (P^[k]) ea - (P^[k + 1]) ea := fun k ↦ by
    ext z; rw [restrictLaplacianLinearEquiv_apply, restrictLaplacian_eq_sub_restrictTransOp hg Kset,
      Function.iterate_succ_apply', Pi.sub_apply]
  have htel : L (∑ n ∈ Finset.range (N + 1), (P^[n]) ea) = ea - (P^[N + 1]) ea := by
    induction N with
    | zero => simpa using hstep 0
    | succ k ih => rw [Finset.sum_range_succ, map_add, ih, hstep (k + 1)]; abel
  have hsymm : ∑ n ∈ Finset.range (N + 1), (P^[n]) ea = L.symm ea - L.symm ((P^[N + 1]) ea) := by
    apply L.injective; rw [htel, map_sub, L.apply_symm_apply, L.apply_symm_apply]
  have hval := congrFun hsymm x; rw [Finset.sum_apply, Pi.sub_apply] at hval
  have hrem_nn : 0 ≤ L.symm ((P^[N + 1]) ea) x :=
    restrictLaplacianLinearEquiv_symm_nonneg hg hK hne
      (fun z ↦ by simpa [P, ea, restrictNormWeightPow_def] using
        restrictNormWeightPow_nonneg hg.isWeighted Kset (N + 1) z a) x
  have hsum_eq : ∑ n ∈ Finset.range (N + 1), restrictNormWeightPow b Kset n x a =
      ∑ n ∈ Finset.range (N + 1), ((P^[n]) ea) x :=
    Finset.sum_congr rfl fun n _ ↦ by simp [P, ea, restrictNormWeightPow_def]
  rw [hsum_eq]; linarith

/-- Finite-subset Green-series bound: for any finite connected subset `Kset` and `a ∈ Kset`,
`∑' n, ENNReal.ofReal (transMatPow (realTransMat b Kset) n a a) ≤ greenFin b Kset a`. -/
theorem tsum_transMatPow_realTransMat_le_greenFin [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset) :
    ∑' n : ℕ, ENNReal.ofReal (transMatPow (realTransMat b Kset) n a a) ≤ greenFin b Kset a := by
  classical
  have hb := hg.isWeighted; have hlf := hg.isLocallyFinite
  by_cases huniv : Kset = Set.univ
  · have hsol1 : IsDirichletSolution b Kset a (fun _ ↦ 1) :=
      isDirichletSolution_iff.mpr ⟨fun _ _ _ ↦ graphLaplacian_const b 1 _, rfl,
        fun w hw ↦ (hw (huniv ▸ Set.mem_univ w)).elim⟩
    have hcap0 : capFin b Kset a = 0 := by
      rw [capFin_def, (eq_dirichletSol_of_isDirichletSolution hb hlf hK hconn ha hsol1).symm,
        graphLaplacian_const, zero_mul]
    rw [(greenFin_eq_top_iff_isInfinitesimal hb hlf Kset a).mpr
      (by rw [hcap0, zero_div]; exact isInfinitesimal_zero)]; exact le_top
  · let u : ValuationSubring.archimedean K :=
      ⟨capFin b Kset a / vertexWeight b a, capFin_div_vertexWeight_mem_archimedean hb hlf Kset a⟩
    rcases eq_or_ne (realPart K u) 0 with hrp0 | hrp_ne
    · rw [greenFin_eq_inv_ofReal hb hlf Kset a, hrp0, ENNReal.ofReal_zero, ENNReal.inv_zero]
      exact le_top
    · have hrp_pos : 0 < realPart K u :=
        (realPart_nonneg (capFin_div_vertexWeight_nonneg hb hlf Kset a)).lt_of_ne' hrp_ne
      let aK : Kset := ⟨a, ha⟩
      have hLinv_pos :
          0 < (restrictLaplacianLinearEquiv hg hK huniv).symm (Pi.single aK 1) aK := by
        simpa [renormDirichletSol_eq_symm hg hK hconn ha huniv, aK] using
          renormDirichletSol_pos hg hK hconn ha huniv aK
      have hLinv_eq :
          (restrictLaplacianLinearEquiv hg hK huniv).symm (Pi.single aK 1) aK = (u : K)⁻¹ := by
        have hinv : capFin b Kset a = vertexWeight b a /
            (restrictLaplacianLinearEquiv hg hK huniv).symm (Pi.single aK 1) aK := by
          simpa [aK] using capFin_eq_vertexWeight_div_restrictLaplacianInv hg hK hconn ha huniv
        change _ = (capFin b Kset a / vertexWeight b a)⁻¹
        rw [hinv]; field_simp [(vertexWeight_pos hg a).ne', hLinv_pos.ne']
      rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun M ↦ ?_; rcases M with _ | N
      · simp
      · let fSub : ℕ → ValuationSubring.archimedean K := fun n ↦
          ⟨restrictNormWeightPow b Kset n aK aK,
            restrictNormWeightPow_mem_archimedean hb hlf Kset n aK aK⟩
        have hsub_le : ((∑ n ∈ Finset.range (N + 1), fSub n : ValuationSubring.archimedean K) : K) ≤
            (⟨(u : K)⁻¹, inv_mem_archimedean_of_realPart_ne_zero hrp_ne⟩ :
              ValuationSubring.archimedean K) := by
          push_cast; exact (sum_range_restrictNormWeightPow_le_inv hg hK huniv aK aK N).trans_eq
            hLinv_eq
        have hrp_le := realPart_mono hsub_le
        rw [realPart_sum, realPart_inv hrp_ne] at hrp_le
        rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦
              (isTransitionMatrix_realTransMat hg Kset).transMatPow_nonneg n a a),
            Finset.sum_congr rfl (fun n _ ↦
              transMatPow_realTransMat_eq_realPart hb hlf Kset n aK aK),
            greenFin_eq_inv_ofReal hb hlf Kset a, ← ENNReal.ofReal_inv_of_pos hrp_pos]
        exact ENNReal.ofReal_le_ofReal hrp_le

private def outBallReal (π : V → V → ℝ) (a : V) : ℕ → Set V
  | 0 => {a}
  | k + 1 => outBallReal π a k ∪ ⋃ x ∈ outBallReal π a k, {z : V | π x z ≠ 0}

private theorem finite_outBallReal {π : V → V → ℝ} (hlfπ : IsLocallyFiniteTransMatrix π) (a : V) :
    ∀ k : ℕ, (outBallReal π a k).Finite
  | 0 => Set.finite_singleton a
  | k + 1 => (finite_outBallReal hlfπ a k).union <|
      (finite_outBallReal hlfπ a k).biUnion fun x _ ↦ isLocallyFiniteTransMatrix_iff.mp hlfπ x

private theorem subset_outBallReal_of_le (π : V → V → ℝ) (a : V) {j k : ℕ} (hjk : j ≤ k) :
    outBallReal π a j ⊆ outBallReal π a k := by
  induction hjk with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Set.subset_union_left

private theorem transMatPow_realTransMat_eq_univ_of_outBall_subset {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b) {U : Set V} {a : V} {N : ℕ}
    (hsub : outBallReal (realTransMat b Set.univ) a N ⊆ U) :
    ∀ {n k : ℕ}, k + n ≤ N → ∀ {x : V}, x ∈ outBallReal (realTransMat b Set.univ) a k →
      ∀ y : V, transMatPow (realTransMat b U) n x y = transMatPow (realTransMat b Set.univ) n x y
  | 0, _, _, _, _, y => by simp [transMatPow_zero]
  | n + 1, k, hkn, x, hx, y => by
    have hxU : x ∈ U := hsub (subset_outBallReal_of_le _ a (by omega) hx)
    rw [transMatPow_succ, transMatPow_succ]; refine tsum_congr fun z ↦ ?_
    rw [realTransMat_of_mem hb hlf hxU z, realTransMat_of_mem hb hlf (Set.mem_univ x) z]
    rcases eq_or_ne (realTransMat b Set.univ x z) 0 with hz0 | hzne
    · rw [realTransMat_of_mem hb hlf (Set.mem_univ x) z] at hz0; simp [hz0]
    · rw [transMatPow_realTransMat_eq_univ_of_outBall_subset hb hlf hsub (k := k + 1) (by omega)
        (Set.mem_union_right _ (Set.mem_biUnion hx hzne)) y]

/-- Full-graph Green-series bound along an exhaustion:
`∑' n, ENNReal.ofReal (transMatPow (realTransMat b Set.univ) n a a) ≤ greenLim b Kseq a`. -/
theorem tsum_transMatPow_realTransMat_univ_le_greenLim [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) (a : V) :
    ∑' n : ℕ, ENNReal.ofReal (transMatPow (realTransMat b Set.univ) n a a) ≤
      greenLim b Kseq a := by
  have hb := hg.isWeighted; have hlf := hg.isLocallyFinite
  rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N ↦ ?_
  obtain ⟨m, hsub⟩ :=
    hEx.exists_subset (finite_outBallReal (isLocallyFiniteTransMatrix_realTransMat hb hlf _) a N)
  have ham : a ∈ Kseq m := hsub (subset_outBallReal_of_le _ a (Nat.zero_le N) (Set.mem_singleton a))
  have hsum_eq : ∑ n ∈ Finset.range N,
      ENNReal.ofReal (transMatPow (realTransMat b Set.univ) n a a) =
      ∑ n ∈ Finset.range N, ENNReal.ofReal (transMatPow (realTransMat b (Kseq m)) n a a) :=
    Finset.sum_congr rfl fun n hn ↦ by
      rw [transMatPow_realTransMat_eq_univ_of_outBall_subset hb hlf hsub (k := 0)
        (by simpa using (Finset.mem_range.mp hn).le) (Set.mem_singleton a)]
  rw [hsum_eq]
  exact (sum_le_tsum (Finset.range N)).trans
    ((tsum_transMatPow_realTransMat_le_greenFin hg (hEx.finite m) (hEx.isConnectedSubset m)
      ham).trans (greenFin_le_greenLim hb hlf hEx ham))

/-- If `a` is recurrent for `realTransMat b Set.univ`, then `greenLim b Kseq a = ⊤`. -/
theorem greenLim_eq_top_of_isRecurrentVertex [Countable V] [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) {a : V}
    (hrec : IsRecurrentVertex b Set.univ a) : greenLim b Kseq a = ⊤ :=
  top_unique (((isTransitionMatrix_realTransMat hg Set.univ).isRecurrentState_iff_tsum_eq_top a).mp
    (isRecurrentVertex_iff.mp hrec) ▸ tsum_transMatPow_realTransMat_univ_le_greenLim hg hEx a)

/-- If `greenLim b Kseq a < ⊤`, then `a` is transient for `realTransMat b Set.univ`. -/
theorem isTransientVertex_of_greenLim_lt_top [Countable V] [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) {a : V}
    (hlt : greenLim b Kseq a < ⊤) : IsTransientVertex b Set.univ a :=
  isTransientVertex_iff_not_isRecurrentVertex.mpr fun hrec ↦
    hlt.ne (greenLim_eq_top_of_isRecurrentVertex hg hEx hrec)
end GreenSeriesBounds

/-! ### Symmetric real component graph `β`, Laplacian `Λ_C`, and Green's function `Γ_C` -/
section ComponentRealGraph
variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Reversibility vertex weight `β(x) = ρ(b(x) / b(a))` on a subset `C : Set V` normalized at `a`
(totalized to `0` when `b(x) / b(a) ∉ K_f`). -/
noncomputable def componentVertexWeight (b : V → V → K) (C : Set V) (a : V) (x : C) : ℝ := by
  classical
  exact if h : vertexWeight b x.1 / vertexWeight b a ∈ ValuationSubring.archimedean K then
    realPart K ⟨vertexWeight b x.1 / vertexWeight b a, h⟩ else 0

theorem componentVertexWeight_def (b : V → V → K) (C : Set V) (a : V) (x : C) :
    componentVertexWeight b C a x = (by
      classical
      exact if h : vertexWeight b x.1 / vertexWeight b a ∈ ValuationSubring.archimedean K then
        realPart K ⟨vertexWeight b x.1 / vertexWeight b a, h⟩ else 0) := by rfl

/-- Symmetric real edge weight `β(x, y) = π_V^b(x, y) * β(x)` on `C : Set V`. -/
noncomputable def componentEdgeWeight (b : V → V → K) (C : Set V) (a : V) (x y : C) : ℝ :=
  realTransMat b Set.univ x.1 y.1 * componentVertexWeight b C a x

theorem componentEdgeWeight_def (b : V → V → K) (C : Set V) (a : V) (x y : C) :
    componentEdgeWeight b C a x y =
      realTransMat b Set.univ x.1 y.1 * componentVertexWeight b C a x := by rfl

/-- Real graph Laplacian `Λ_C = graphLaplacian (componentEdgeWeight b C a)` on `C → ℝ`. -/
noncomputable def componentLaplacian (b : V → V → K) (C : Set V) (a : V) : (C → ℝ) → (C → ℝ) :=
  graphLaplacian (componentEdgeWeight b C a)

theorem componentLaplacian_def (b : V → V → K) (C : Set V) (a : V) :
    componentLaplacian b C a = graphLaplacian (componentEdgeWeight b C a) := by rfl

/-- Green's function `Γ_C(x, y) = ∑' n, ENNReal.ofReal (p_β^{(n)}(x, y) / β(y))` of `(C, β)`. -/
noncomputable def componentGreen (b : V → V → K) (C : Set V) (a : V) (x y : C) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (normWeightPow (componentEdgeWeight b C a) n x y /
    vertexWeight (componentEdgeWeight b C a) y)

theorem componentGreen_def (b : V → V → K) (C : Set V) (a : V) (x y : C) :
    componentGreen b C a x y = ∑' n : ℕ, ENNReal.ofReal
      (normWeightPow (componentEdgeWeight b C a) n x y /
        vertexWeight (componentEdgeWeight b C a) y) := by rfl

/-- On any irreducible class `C` of `realTransMat b Set.univ` with `a ∈ C`, `b(x) / b(a) ∈ K_f`. -/
theorem vertexWeight_div_mem_archimedean_of_isIrreducibleClass {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b) {C : Set V}
    (hC : IsIrreducibleClass (realTransMat b Set.univ) C) {a : V} (ha : a ∈ C) (x : C) :
    vertexWeight b x.1 / vertexWeight b a ∈ ValuationSubring.archimedean K :=
  div_mem_archimedean_of_asympLe (asympEq_iff.mp
    (asympEq_vertexWeight_of_communicates_realTransMat hb hlf (hC.communicates x.2 ha))).1

/-- Evaluation of `componentVertexWeight b C a x` on an irreducible class `C`. -/
theorem componentVertexWeight_eq_realPart {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {C : Set V}
    (hC : IsIrreducibleClass (realTransMat b Set.univ) C) {a : V} (ha : a ∈ C) (x : C) :
    componentVertexWeight b C a x = realPart K ⟨vertexWeight b x.1 / vertexWeight b a,
      vertexWeight_div_mem_archimedean_of_isIrreducibleClass hb hlf hC ha x⟩ := by
  classical
  simp [componentVertexWeight_def,
    vertexWeight_div_mem_archimedean_of_isIrreducibleClass hb hlf hC ha x]

/-- Normalization `componentVertexWeight b C a ⟨a, ha⟩ = 1` at the base vertex `a ∈ C`. -/
@[simp]
theorem componentVertexWeight_self [Nontrivial V] {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {C : Set V} {a : V} (ha : a ∈ C) : componentVertexWeight b C a ⟨a, ha⟩ = 1 := by
  classical
  have h1 : vertexWeight b a / vertexWeight b a = 1 := div_self (vertexWeight_pos hg a).ne'
  have hmem : vertexWeight b a / vertexWeight b a ∈ ValuationSubring.archimedean K :=
    h1 ▸ (ValuationSubring.archimedean K).one_mem
  rw [componentVertexWeight_def]; simp only [hmem, ↓reduceDIte]
  rw [show (⟨vertexWeight b a / vertexWeight b a, hmem⟩ : ValuationSubring.archimedean K) = 1 from
    Subtype.ext h1, realPart_one]

/-- Strict positivity `0 < componentVertexWeight b C a x` on an irreducible class `C`. -/
theorem componentVertexWeight_pos [Nontrivial V] {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {C : Set V} (hC : IsIrreducibleClass (realTransMat b Set.univ) C) {a : V} (ha : a ∈ C)
    (x : C) : 0 < componentVertexWeight b C a x := by
  have hbw := asympEq_vertexWeight_of_communicates_realTransMat hg.isWeighted hg.isLocallyFinite
    (hC.communicates x.2 ha)
  rw [componentVertexWeight_eq_realPart hg.isWeighted hg.isLocallyFinite hC ha x]
  exact (realPart_div_pos_iff_asympEq (vertexWeight_pos hg x.1).le (vertexWeight_pos hg a)
    (asympEq_iff.mp hbw).1).mpr hbw

/-- Every essential component `C` of `b` with respect to `Set.univ` has at least two vertices. -/
theorem nontrivial_of_isEssentialComponent_univ [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {C : Set V} (hC : IsEssentialComponent b Set.univ C) :
    Nontrivial C := by
  obtain ⟨hess, _⟩ := (isEssentialComponent_iff_isEssentialClass_and_subset hg).mp hC
  obtain ⟨a, ha⟩ := hess.isIrreducibleClass.nonempty
  have hex : ∃ y : V, realTransMat b Set.univ a y ≠ 0 := by
    by_contra hall; push Not at hall
    have h1 := (isTransitionMatrix_realTransMat hg Set.univ).tsum_eq_one a; simp [hall] at h1
  obtain ⟨y, hy_ne0⟩ := hex
  have hya : y ≠ a := fun h ↦ hy_ne0 (h ▸ realTransMat_diag_of_mem hg.isWeighted
    hg.isLocallyFinite (Set.mem_univ a))
  exact ⟨⟨⟨a, ha⟩, ⟨y, hess.isClosedStateSet.mem_of_adjStep ha (adjStep_iff.mpr hy_ne0)⟩,
    fun h ↦ hya (Subtype.ext_iff.mp h).symm⟩⟩

/-- On any irreducible class `C` (and hence on any essential component), `componentEdgeWeight b C a`
is a connected, locally finite, symmetric real weighted graph on `C`. -/
theorem isOrderedFieldGraph_componentEdgeWeight_of_isIrreducibleClass [Nontrivial V]
    {b : V → V → K} (hg : IsOrderedFieldGraph b) {C : Set V}
    (hC : IsIrreducibleClass (realTransMat b Set.univ) C) {a : V} (ha : a ∈ C) :
    IsOrderedFieldGraph (componentEdgeWeight b C a) := by
  have hb := hg.isWeighted; have hlf := hg.isLocallyFinite
  have hβ_pos := componentVertexWeight_pos hg hC ha
  have hsymm : ∀ x y : C,
      componentEdgeWeight b C a x y = componentEdgeWeight b C a y x := fun x y ↦ by
    rw [componentEdgeWeight_def, componentEdgeWeight_def,
      realTransMat_of_mem hb hlf (Set.mem_univ x.1) y.1,
      realTransMat_of_mem hb hlf (Set.mem_univ y.1) x.1,
      componentVertexWeight_eq_realPart hb hlf hC ha x,
      componentVertexWeight_eq_realPart hb hlf hC ha y, ← realPart_mul, ← realPart_mul]
    congr 1; apply Subtype.ext; push_cast; rw [normWeight_def, normWeight_def, hb.symm x.1 y.1]
    field_simp [(vertexWeight_pos hg x.1).ne', (vertexWeight_pos hg y.1).ne',
      (vertexWeight_pos hg a).ne']
  refine isOrderedFieldGraph_iff.mpr ⟨isWeightedGraph_iff.mpr
    ⟨fun x y ↦ mul_nonneg (realTransMat_nonneg hb Set.univ x.1 y.1) (hβ_pos x).le, hsymm, fun x ↦ by
      rw [componentEdgeWeight_def, realTransMat_diag_of_mem hb hlf (Set.mem_univ x.1), zero_mul]⟩,
    isConnectedGraph_iff.mpr fun x y ↦ ?_,
    isLocallyFiniteGraph_iff.mpr fun x ↦ ((isLocallyFiniteTransMatrix_iff.mp
      (isLocallyFiniteTransMatrix_realTransMat hb hlf Set.univ) x.1).preimage
      Subtype.coe_injective.injOn).subset fun y hy h0 ↦ by
        rw [Set.mem_ofPred_eq, graphAdj_iff, componentEdgeWeight_def, h0, zero_mul] at hy
        exact lt_irrefl 0 hy⟩
  have hcomm := hC.communicates x.2 y.2
  obtain ⟨n, γ, hγ0, hγlast, hdir⟩ :=
    reaches_iff_exists_directedPath.mp (communicates_iff.mp hcomm).1
  have hprefix : ∀ k : Fin (n + 1), Reaches (realTransMat b Set.univ) x.1 (γ k) := fun k ↦ by
    induction k using Fin.induction with
    | zero => simp [hγ0]
    | succ i ih => exact ih.trans (AdjStep.reaches (isDirectedPath_iff.mp hdir i))
  have hsub : ∀ m : ℕ, (hm : m ≤ n) →
      Reaches (realTransMat b Set.univ) (γ ⟨n - m, by omega⟩) y.1 := fun m ↦ by
    induction m with
    | zero => intro _; simpa [Fin.last] using hγlast ▸ Reaches.refl (γ (Fin.last n))
    | succ m ih =>
      intro hm; let i : Fin n := ⟨n - (m + 1), by omega⟩
      have heq : i.succ = ⟨n - m, by omega⟩ := by ext; simp [i]; omega
      exact (AdjStep.reaches (heq ▸ isDirectedPath_iff.mp hdir i)).trans (ih (by omega))
  have hmemC : ∀ k : Fin (n + 1), γ k ∈ C := fun k ↦ by
    have heq : (⟨n - (n - k.1), by omega⟩ : Fin (n + 1)) = k := by ext; simp; omega
    have hsuf : Reaches (realTransMat b Set.univ) (γ k) y.1 := by
      simpa [heq] using hsub (n - k.1) (by omega)
    rw [hC.eq_irreducibleClass x.2, mem_irreducibleClass_iff]
    exact communicates_iff.mpr ⟨hprefix k, hsuf.trans (communicates_iff.mp hcomm).2⟩
  refine ⟨n, fun k ↦ ⟨γ k, hmemC k⟩, Subtype.ext hγ0, Subtype.ext hγlast,
    isGraphPath_iff.mpr ⟨fun _ ↦ trivial, fun i ↦ ?_⟩⟩
  rw [graphAdj_iff, componentEdgeWeight_def]
  exact mul_pos ((realTransMat_nonneg hb Set.univ _ _).lt_of_ne'
    (adjStep_iff.mp (isDirectedPath_iff.mp hdir i))) (hβ_pos _)

private theorem irred_of_ess [Nontrivial V] {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {C : Set V} (hC : IsEssentialComponent b Set.univ C) :
    IsIrreducibleClass (realTransMat b Set.univ) C :=
  ((isEssentialComponent_iff_isEssentialClass_and_subset hg).mp hC).1.isIrreducibleClass

/-- On an essential component `C` (`a ∈ C`), `componentEdgeWeight b C a` is an
`IsOrderedFieldGraph`. -/
theorem isOrderedFieldGraph_componentEdgeWeight [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {C : Set V} (hC : IsEssentialComponent b Set.univ C)
    {a : V} (ha : a ∈ C) : IsOrderedFieldGraph (componentEdgeWeight b C a) :=
  isOrderedFieldGraph_componentEdgeWeight_of_isIrreducibleClass hg (irred_of_ess hg hC) ha

private theorem finsum_sub_eq_tsum_of_subset {C : Set V} {f : V → ℝ}
    (hfinV : (Function.support f).Finite) (hsubC : Function.support f ⊆ C) :
    (∑ᶠ y : C, f y.1) = ∑' y : V, f y := by
  rw [finsum_set_coe_eq_finsum_mem C (f := f), finsum_mem_def]
  have hind : Set.indicator C f = f := funext fun z ↦ by
    by_cases hz : z ∈ C
    · simp [Set.indicator_of_mem hz]
    · simp [Set.indicator_of_notMem hz, not_not.mp fun h0 ↦ hz (hsubC h0)]
  rw [hind, finsum_eq_sum _ hfinV,
    tsum_eq_sum fun z hz ↦ not_not.mp fun hne ↦ hz (hfinV.mem_toFinset.mpr hne)]

/-- On essential `C`, `vertexWeight (componentEdgeWeight b C a) x = componentVertexWeight b C a x`.
-/
theorem vertexWeight_componentEdgeWeight [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {C : Set V} (hC : IsEssentialComponent b Set.univ C)
    (a : V) (x : C) :
    vertexWeight (componentEdgeWeight b C a) x = componentVertexWeight b C a x := by
  obtain ⟨hess, _⟩ := (isEssentialComponent_iff_isEssentialClass_and_subset hg).mp hC
  have hsum1 : (∑ᶠ y : C, realTransMat b Set.univ x.1 y.1) = 1 :=
    (finsum_sub_eq_tsum_of_subset
      (isLocallyFiniteTransMatrix_iff.mp (isLocallyFiniteTransMatrix_realTransMat hg.isWeighted
        hg.isLocallyFinite Set.univ) x.1)
      fun _ hz ↦ hess.isClosedStateSet.mem_of_adjStep x.2 (adjStep_iff.mpr hz)).trans
      ((isTransitionMatrix_realTransMat hg Set.univ).tsum_eq_one x.1)
  rw [vertexWeight_def]; simp_rw [componentEdgeWeight_def]; rw [← finsum_mul, hsum1, one_mul]

/-- On essential `C`, `normWeight (componentEdgeWeight b C a) x y = realTransMat b Set.univ x y`. -/
theorem normWeight_componentEdgeWeight [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {C : Set V} (hC : IsEssentialComponent b Set.univ C)
    {a : V} (ha : a ∈ C) (x y : C) :
    normWeight (componentEdgeWeight b C a) x y = realTransMat b Set.univ x.1 y.1 := by
  rw [normWeight_def, componentEdgeWeight_def, vertexWeight_componentEdgeWeight hg hC a x,
    mul_div_cancel_right₀ _ (componentVertexWeight_pos hg (irred_of_ess hg hC) ha x).ne']

/-- On essential `C`, `normWeightPow (componentEdgeWeight b C a)` matches `realTransMat` powers. -/
theorem normWeightPow_componentEdgeWeight [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {C : Set V} (hC : IsEssentialComponent b Set.univ C)
    {a : V} (ha : a ∈ C) (n : ℕ) (x y : C) :
    normWeightPow (componentEdgeWeight b C a) n x y =
      transMatPow (realTransMat b Set.univ) n x.1 y.1 := by
  obtain ⟨hess, _⟩ := (isEssentialComponent_iff_isEssentialClass_and_subset hg).mp hC
  have hlfπ := isLocallyFiniteTransMatrix_realTransMat hg.isWeighted hg.isLocallyFinite Set.univ
  induction n generalizing x with
  | zero =>
    rcases eq_or_ne x y with rfl | hne
    · simp
    · simp [normWeightPow_zero_of_ne _ hne,
        transMatPow_zero_of_ne _ (fun h ↦ hne (Subtype.ext h))]
  | succ n ih =>
    rw [normWeightPow_succ, transMatPow_succ]; simp_rw [normWeight_componentEdgeWeight hg hC ha, ih]
    exact finsum_sub_eq_tsum_of_subset
      (f := fun z ↦ realTransMat b Set.univ x.1 z * transMatPow (realTransMat b Set.univ) n z y.1)
      ((isLocallyFiniteTransMatrix_iff.mp hlfπ x.1).subset fun _ hz ↦ left_ne_zero_of_mul hz)
      fun _ hz ↦ hess.isClosedStateSet.mem_of_adjStep x.2 (adjStep_iff.mpr (left_ne_zero_of_mul hz))

/-- At `⟨a, ha⟩`, `componentGreen b C a ⟨a, ha⟩ ⟨a, ha⟩` equals the diagonal Green series. -/
theorem componentGreen_diag_self [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {C : Set V} (hC : IsEssentialComponent b Set.univ C)
    {a : V} (ha : a ∈ C) :
    componentGreen b C a ⟨a, ha⟩ ⟨a, ha⟩ =
      ∑' n : ℕ, ENNReal.ofReal (transMatPow (realTransMat b Set.univ) n a a) := by
  rw [componentGreen_def]; refine tsum_congr fun n ↦ ?_
  rw [normWeightPow_componentEdgeWeight hg hC ha n ⟨a, ha⟩ ⟨a, ha⟩,
    vertexWeight_componentEdgeWeight hg hC a ⟨a, ha⟩, componentVertexWeight_self hg ha, div_one]

/-! ### Equality `G(a) = Γ_C(a, a)` on essential components -/

private theorem componentLaplacian_realPart_dirichletSol [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {C : Set V} (hC : IsEssentialComponent b Set.univ C)
    {a : V} (ha : a ∈ C) (Kset : Set V) (x : C) :
    graphLaplacian b (dirichletSol b Kset a) x.1 ∈ ValuationSubring.archimedean K ∧
      ∀ hmem : graphLaplacian b (dirichletSol b Kset a) x.1 ∈ ValuationSubring.archimedean K,
        componentLaplacian b C a
          (fun y : C ↦ realPart K ⟨dirichletSol b Kset a y.1,
            dirichletSol_mem_archimedean b Kset a y.1⟩) x =
          realPart K ⟨graphLaplacian b (dirichletSol b Kset a) x.1, hmem⟩ := by
  have hb := hg.isWeighted; have hlf := hg.isLocallyFinite
  obtain ⟨hess, _⟩ := (isEssentialComponent_iff_isEssentialClass_and_subset hg).mp hC
  have _ : Nontrivial C := nontrivial_of_isEssentialComponent_univ hg hC
  have hgβ := isOrderedFieldGraph_componentEdgeWeight hg hC ha
  let v := dirichletSol b Kset a; let S : Finset V := (hlf.finite_adj x.1).toFinset
  let subLap : ValuationSubring.archimedean K :=
    ⟨v x.1, dirichletSol_mem_archimedean b Kset a x.1⟩ -
      ∑ z ∈ S, ⟨v z, dirichletSol_mem_archimedean b Kset a z⟩ *
        ⟨normWeight b x.1 z, normWeight_mem_archimedean hb hlf x.1 z⟩
  have hsub_coe : (subLap : K) = graphLaplacian b v x.1 := by
    rw [graphLaplacian_eq_sub_transOp hb hlf v (vertexWeight_pos hg x.1).ne',
      transOp_eq_sum hb hlf v x.1]; dsimp [subLap]; push_cast; rfl
  refine ⟨hsub_coe ▸ subLap.2, fun hmem ↦ ?_⟩
  rw [show (⟨graphLaplacian b v x.1, hmem⟩ : ValuationSubring.archimedean K) = subLap from
      Subtype.ext hsub_coe.symm, realPart_sub, realPart_sum, componentLaplacian_def,
    graphLaplacian_eq_sub_transOp hgβ.isWeighted hgβ.isLocallyFinite _
      (vertexWeight_pos hgβ x).ne', transOp_def]
  congr 1; simp_rw [normWeight_componentEdgeWeight hg hC ha x]
  let g : V → ℝ := fun z ↦
    realPart K ⟨v z, dirichletSol_mem_archimedean b Kset a z⟩ * realTransMat b Set.univ x.1 z
  have hsupp_g : Function.support g ⊆ (S : Set V) := fun z hz ↦ by
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    have hπ_ne : realTransMat b Set.univ x.1 z ≠ 0 := right_ne_zero_of_mul hz
    rw [realTransMat_of_mem hb hlf (Set.mem_univ x.1) z] at hπ_ne
    have hp_ne : normWeight b x.1 z ≠ 0 := fun h0 ↦ hπ_ne (by
      rw [show (⟨normWeight b x.1 z, _⟩ : ValuationSubring.archimedean K) = 0 from Subtype.ext h0,
        realPart_zero])
    exact (normWeight_pos_iff hb hlf).mp ((normWeight_nonneg hb x.1 z).lt_of_ne' hp_ne)
  change (∑ᶠ y : C, g y.1) = _
  rw [finsum_sub_eq_tsum_of_subset (S.finite_toSet.subset hsupp_g) (fun _ hz ↦
      hess.isClosedStateSet.mem_of_adjStep x.2 (adjStep_iff.mpr (right_ne_zero_of_mul hz))),
    tsum_eq_sum fun z hzS ↦ not_not.mp fun hne ↦ hzS (Finset.mem_coe.mp (hsupp_g hne))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  dsimp [g]; rw [realTransMat_of_mem hb hlf (Set.mem_univ x.1) z, ← realPart_mul]; rfl

private theorem greenFin_real_eq_tsum_restrictNormWeightPow {W : Type*} [Nontrivial W]
    {β : W → W → ℝ} (hgβ : IsOrderedFieldGraph β) {U : Set W} (hU : U.Finite)
    (hconnU : IsConnectedSubset β U) (hne : U ≠ Set.univ) {a : W} (haU : a ∈ U)
    (hbw1 : vertexWeight β a = 1) :
    greenFin β U a = ∑' k : ℕ, ENNReal.ofReal (restrictNormWeightPow β U k ⟨a, haU⟩ ⟨a, haU⟩) := by
  classical
  let aU : U := ⟨a, haU⟩; let L := restrictLaplacianLinearEquiv hgβ hU hne
  let ea : U → ℝ := Pi.single aU 1
  have hea_nn : ∀ y : U, 0 ≤ ea y := fun y ↦ by
    dsimp [ea]; rcases eq_or_ne y aU with rfl | hya <;> simp [*]
  have hsum_x : ∀ x : U, Summable (fun k ↦ restrictNormWeightPow β U k x aU) := fun x ↦
    summable_of_sum_range_le (fun k ↦ restrictNormWeightPow_nonneg hgβ.isWeighted U k x aU) fun
      | 0 => by simpa using restrictLaplacianLinearEquiv_symm_nonneg hgβ hU hne hea_nn x
      | M + 1 => sum_range_restrictNormWeightPow_le_inv hgβ hU hne aU x M
  let g : U → ℝ := fun x ↦ ∑' k : ℕ, restrictNormWeightPow β U k x aU
  let _ : Fintype U := hU.fintype
  have hLg : L g = ea := by
    ext x
    rw [restrictLaplacianLinearEquiv_apply, restrictLaplacian_eq_sub_restrictTransOp hgβ U g x,
      restrictTransOp_apply, finsum_eq_sum_of_fintype]
    have hcomm_sum : ∑ y : U, g y * normWeight β x.1 y.1 =
        ∑' k : ℕ, restrictNormWeightPow β U (k + 1) x aU := by
      simp_rw [show ∀ y : U, g y * normWeight β x.1 y.1 =
          ∑' k : ℕ, normWeight β x.1 y.1 * restrictNormWeightPow β U k y aU from fun y ↦ by
        dsimp [g]; rw [← tsum_mul_right]; exact tsum_congr fun _ ↦ mul_comm _ _]
      rw [← Summable.tsum_finsetSum fun y _ ↦ (hsum_x y).mul_left (normWeight β x.1 y.1)]
      exact tsum_congr fun k ↦ by rw [restrictNormWeightPow_succ, finsum_eq_sum_of_fintype]
    have hsplit : g x = restrictNormWeightPow β U 0 x aU +
        ∑' k : ℕ, restrictNormWeightPow β U (k + 1) x aU := (hsum_x x).tsum_eq_zero_add
    have h0_eq : restrictNormWeightPow β U 0 x aU = ea x := by
      rcases eq_or_ne x aU with rfl | hxa <;> simp [ea, restrictNormWeightPow_zero_of_ne, *]
    linarith
  have hg_eq : g = L.symm ea := L.injective (hLg.trans (L.apply_symm_apply ea).symm)
  have hcap_inv : (capFin β U a)⁻¹ = g aU := by
    have h := capFin_eq_vertexWeight_div_restrictLaplacianInv hgβ hU hconnU haU hne
    rw [hbw1, ← hg_eq] at h; rw [h, one_div, inv_inv]
  rw [greenFin_eq_inv_ofReal hgβ.isWeighted hgβ.isLocallyFinite U a, realPart_real]
  change (ENNReal.ofReal (capFin β U a / vertexWeight β a))⁻¹ = _
  rw [hbw1, div_one, ← ENNReal.ofReal_inv_of_pos (capFin_pos hgβ hU hconnU haU hne), hcap_inv,
    ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ restrictNormWeightPow_nonneg hgβ.isWeighted U k aU aU) (hsum_x aU)]

/-- On essential `C` (`a ∈ C`), `greenLim` equals `componentGreen b C a ⟨a, ha⟩ ⟨a, ha⟩` and the
diagonal Green series of `realTransMat b Set.univ`. -/
theorem greenLim_eq_componentGreen [Countable V] [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq)
    {C : Set V} (hC : IsEssentialComponent b Set.univ C) {a : V} (ha : a ∈ C) :
    greenLim b Kseq a = componentGreen b C a ⟨a, ha⟩ ⟨a, ha⟩ ∧
      componentGreen b C a ⟨a, ha⟩ ⟨a, ha⟩ =
        ∑' n : ℕ, ENNReal.ofReal (transMatPow (realTransMat b Set.univ) n a a) := by
  classical
  have hdiag := componentGreen_diag_self hg hC ha; refine ⟨?_, hdiag⟩
  rw [hdiag]; refine le_antisymm ?_ (tsum_transMatPow_realTransMat_univ_le_greenLim hg hEx a)
  by_cases hfinC : C.Finite
  · rw [((isTransitionMatrix_realTransMat hg Set.univ).isRecurrentState_iff_tsum_eq_top a).mp
      (isRecurrentVertex_iff.mp (hC.isRecurrentVertex_of_finite hg hfinC ha))]; exact le_top
  · have _ : Infinite C := Set.infinite_coe_iff.mpr hfinC; have _ : Countable C := Subtype.countable
    have _ : Nontrivial C := nontrivial_of_isEssentialComponent_univ hg hC
    let aC : C := ⟨a, ha⟩; let _ : Nonempty C := ⟨aC⟩; let β := componentEdgeWeight b C a
    have hgβ := isOrderedFieldGraph_componentEdgeWeight hg hC ha
    obtain ⟨Cseq, hExC⟩ := exists_isExhaustion hgβ
    have hbw_aC : vertexWeight β aC = 1 := by
      rw [vertexWeight_componentEdgeWeight hg hC a aC, componentVertexWeight_self hg ha]
    have hle_β : greenLim b Kseq a ≤ greenLim β Cseq aC := by
      obtain ⟨n₀, han₀⟩ := hEx.exists_mem a
      refine le_of_tendsto (tendsto_greenFin_greenLim hg.isWeighted hg.isLocallyFinite hEx a)
        (Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩)
      have han : a ∈ Kseq n := hEx.monotone hn han₀
      let ν : C → ℝ := fun x ↦ realPart K ⟨dirichletSol b (Kseq n) a x.1,
        dirichletSol_mem_archimedean b (Kseq n) a x.1⟩
      obtain ⟨m, hsub_m⟩ := hExC.exists_subset ((hEx.finite n).preimage Subtype.coe_injective.injOn)
      have haCm : aC ∈ Cseq m := hsub_m han
      have hν_zero : ∀ x : C, x.1 ∉ Kseq n → ν x = 0 := fun x hxKn ↦ by
        dsimp [ν]; rw [show (⟨dirichletSol b (Kseq n) a x.1, _⟩ :
          ValuationSubring.archimedean K) = 0 from Subtype.ext
          (dirichletSol_of_notMem (Kseq n) a hxKn), realPart_zero]
      have hν_out : ∀ x : C, x ∉ Cseq m → ν x = 0 := fun x hxCm ↦
        hν_zero x fun h ↦ hxCm (hsub_m h)
      have hν_supp : (Function.support ν).Finite :=
        (hExC.finite m).subset fun x hx ↦ not_not.mp fun hxm ↦ hx (hν_out x hxm)
      have hν_a : ν aC = 1 := by
        dsimp [ν]; rw [show (⟨dirichletSol b (Kseq n) a a, _⟩ :
          ValuationSubring.archimedean K) = 1 from Subtype.ext
          (dirichletSol_self hg.isWeighted hg.isLocallyFinite (hEx.finite n)
            (hEx.isConnectedSubset n) han), realPart_one]
      let capR : ℝ := realPart K ⟨capFin b (Kseq n) a / vertexWeight b a,
        capFin_div_vertexWeight_mem_archimedean hg.isWeighted hg.isLocallyFinite (Kseq n) a⟩
      have hQν : energyForm β ν = capR := by
        rw [energyForm_def,
          ← finsum_vertexWeight_mul_graphLaplacian hgβ.isWeighted hgβ.isLocallyFinite ν hν_supp]
        have hsum_single : ∑ᶠ x : C, vertexWeight β x * ν x * graphLaplacian β ν x =
            ∑ᶠ x : C, (if x = aC then capR else 0) := by
          refine finsum_congr fun x ↦ ?_
          obtain ⟨hmem_x, hlap_x⟩ := componentLaplacian_realPart_dirichletSol hg hC ha (Kseq n) x
          rw [← componentLaplacian_def, hlap_x hmem_x]
          rcases eq_or_ne x aC with rfl | hxa
          · simp only [↓reduceIte, hbw_aC, hν_a, one_mul]; congr 1; apply Subtype.ext
            change graphLaplacian b (dirichletSol b (Kseq n) a) a =
              capFin b (Kseq n) a / vertexWeight b a
            rw [capFin_def, mul_div_cancel_right₀ _ (vertexWeight_pos hg a).ne']
          · simp only [hxa, ↓reduceIte]; by_cases hxKn : x.1 ∈ Kseq n
            · rw [show (⟨graphLaplacian b (dirichletSol b (Kseq n) a) x.1, hmem_x⟩ :
                ValuationSubring.archimedean K) = 0 from Subtype.ext
                  (dirichletSol_laplacian_eq_zero hg.isWeighted hg.isLocallyFinite (hEx.finite n)
                    (hEx.isConnectedSubset n) han hxKn (fun h ↦ hxa (Subtype.ext h))),
                realPart_zero, mul_zero]
            · rw [hν_zero x hxKn, mul_zero, zero_mul]
        rw [hsum_single]; simp_rw [← finsum_eq_if, finsum_cond_eq_left]
      have hcap_le : capFin β (Cseq m) aC ≤ energyForm β ν := by
        rw [capFin_eq_energyForm hgβ.isWeighted hgβ.isLocallyFinite (hExC.finite m)
          (hExC.isConnectedSubset m) haCm]
        exact energyForm_dirichletSol_le hgβ.isWeighted hgβ.isLocallyFinite (hExC.finite m)
          (hExC.isConnectedSubset m) haCm hν_supp hν_a hν_out
      have hgfin_le : greenFin b (Kseq n) a ≤ greenFin β (Cseq m) aC := by
        rw [greenFin_eq_inv_ofReal hg.isWeighted hg.isLocallyFinite (Kseq n) a,
          greenFin_eq_inv_ofReal hgβ.isWeighted hgβ.isLocallyFinite (Cseq m) aC, realPart_real]
        change (ENNReal.ofReal capR)⁻¹ ≤
          (ENNReal.ofReal (capFin β (Cseq m) aC / vertexWeight β aC))⁻¹
        rw [hbw_aC, div_one, ENNReal.inv_le_inv]; exact ENNReal.ofReal_le_ofReal (hQν ▸ hcap_le)
      exact hgfin_le.trans (greenFin_le_greenLim hgβ.isWeighted hgβ.isLocallyFinite hExC haCm)
    refine hle_β.trans ?_
    obtain ⟨m₀, haCm₀⟩ := hExC.exists_mem aC
    refine le_of_tendsto (tendsto_greenFin_greenLim hgβ.isWeighted hgβ.isLocallyFinite hExC aC)
      (Filter.eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩)
    have haCm : aC ∈ Cseq m := hExC.monotone hm haCm₀
    have hne_m : Cseq m ≠ Set.univ := fun h ↦ Set.infinite_univ (h ▸ hExC.finite m)
    rw [greenFin_real_eq_tsum_restrictNormWeightPow hgβ (hExC.finite m) (hExC.isConnectedSubset m)
      hne_m haCm hbw_aC]
    exact tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal ((restrictNormWeightPow_le_normWeightPow
      hgβ.isWeighted hgβ.isLocallyFinite (Cseq m) k ⟨aC, haCm⟩ ⟨aC, haCm⟩).trans_eq
      (normWeightPow_componentEdgeWeight hg hC ha k aC aC))

end ComponentRealGraph

/-! ### Complete recurrence and transience characterizations -/
section Characterizations
variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem isTransientClass_iff_not_isRecurrentClass [Countable V] [Nontrivial V]
    {b : V → V → K} (hg : IsOrderedFieldGraph b) {C : Set V}
    (hC : IsIrreducibleClass (realTransMat b Set.univ) C) :
    IsTransientClass (realTransMat b Set.univ) C ↔ ¬ IsRecurrentClass (realTransMat b Set.univ) C :=
  ⟨fun htr hrec ↦ let ⟨_, ha⟩ := hC.nonempty
    (isTransientState_iff.mp (htr.isTransientState ha)) (hrec.isRecurrentState ha),
   fun hnr ↦ (hC.isRecurrentClass_or_isTransientClass
     (isTransitionMatrix_realTransMat hg Set.univ)).resolve_left hnr⟩

/-- An essential component `C` is recurrent iff `greenLim b Kseq a = ⊤` for some `a ∈ C`. -/
theorem IsEssentialComponent.isRecurrentClass_iff_exists_greenLim_eq_top
    [Countable V] [Nontrivial V] {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) {C : Set V}
    (hC : IsEssentialComponent b Set.univ C) :
    IsRecurrentClass (realTransMat b Set.univ) C ↔ ∃ a ∈ C, greenLim b Kseq a = ⊤ := by
  have hπ := isTransitionMatrix_realTransMat hg Set.univ
  refine ⟨fun hrec ↦ let ⟨a, ha⟩ := (irred_of_ess hg hC).nonempty
    ⟨a, ha, greenLim_eq_top_of_isRecurrentVertex hg hEx
      (isRecurrentVertex_iff.mpr (hrec.isRecurrentState ha))⟩, fun ⟨a, ha, htop⟩ ↦ ?_⟩
  obtain ⟨hG1, hG2⟩ := greenLim_eq_componentGreen hg hEx hC ha
  exact hπ.isRecurrentClass_iff_exists.mpr ⟨irred_of_ess hg hC, a, ha,
    (hπ.isRecurrentState_iff_tsum_eq_top a).mpr ((hG1.trans hG2).symm.trans htop)⟩

/-- An essential component `C` is recurrent iff `greenLim b Kseq a = ⊤` for all `a ∈ C`. -/
theorem IsEssentialComponent.isRecurrentClass_iff_forall_greenLim_eq_top
    [Countable V] [Nontrivial V] {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) {C : Set V}
    (hC : IsEssentialComponent b Set.univ C) :
    IsRecurrentClass (realTransMat b Set.univ) C ↔ ∀ a ∈ C, greenLim b Kseq a = ⊤ := by
  rw [hC.isRecurrentClass_iff_exists_greenLim_eq_top hg hEx]
  exact ⟨fun ⟨a₀, ha₀, htop⟩ a ha ↦ (greenLim_eq_top_iff_of_communicates hg hEx
    ((irred_of_ess hg hC).communicates ha₀ ha)).mp htop, fun hall ↦
    let ⟨a₀, ha₀⟩ := (irred_of_ess hg hC).nonempty; ⟨a₀, ha₀, hall a₀ ha₀⟩⟩

/-- An essential component `C` is transient iff `greenLim b Kseq a < ⊤` for some `a ∈ C`. -/
theorem IsEssentialComponent.isTransientClass_iff_exists_greenLim_lt_top
    [Countable V] [Nontrivial V] {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) {C : Set V}
    (hC : IsEssentialComponent b Set.univ C) :
    IsTransientClass (realTransMat b Set.univ) C ↔ ∃ a ∈ C, greenLim b Kseq a < ⊤ := by
  rw [isTransientClass_iff_not_isRecurrentClass hg (irred_of_ess hg hC),
    hC.isRecurrentClass_iff_forall_greenLim_eq_top hg hEx]; push Not; simp_rw [lt_top_iff_ne_top]

/-- An essential component `C` is transient iff `greenLim b Kseq a < ⊤` for all `a ∈ C`. -/
theorem IsEssentialComponent.isTransientClass_iff_forall_greenLim_lt_top
    [Countable V] [Nontrivial V] {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) {C : Set V}
    (hC : IsEssentialComponent b Set.univ C) :
    IsTransientClass (realTransMat b Set.univ) C ↔ ∀ a ∈ C, greenLim b Kseq a < ⊤ := by
  rw [hC.isTransientClass_iff_exists_greenLim_lt_top hg hEx]
  exact ⟨fun ⟨a₀, ha₀, hlt⟩ a ha ↦ (greenLim_lt_top_iff_of_communicates hg hEx
    ((irred_of_ess hg hC).communicates ha₀ ha)).mp hlt, fun hall ↦
    let ⟨a₀, ha₀⟩ := (irred_of_ess hg hC).nonempty; ⟨a₀, ha₀, hall a₀ ha₀⟩⟩

/-- Strongly connected `C` is recurrent iff essential and `greenLim b Kseq a = ⊤` for some `a ∈ C`.
-/
theorem IsStronglyConnectedComponent.isRecurrentClass_iff
    [Countable V] [Nontrivial V] {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) {C : Set V}
    (hC : IsStronglyConnectedComponent b Set.univ C) :
    IsRecurrentClass (realTransMat b Set.univ) C ↔
      IsEssentialComponent b Set.univ C ∧ ∃ a ∈ C, greenLim b Kseq a = ⊤ := by
  refine ⟨fun hrec ↦ ?_, fun ⟨hess, hex⟩ ↦
    (hess.isRecurrentClass_iff_exists_greenLim_eq_top hg hEx).mpr hex⟩
  have hessC := hrec.isEssentialClass (isTransitionMatrix_realTransMat hg Set.univ)
  have hess : IsEssentialComponent b Set.univ C := isEssentialComponent_univ_iff.mpr
    (isInternalEssentialComponent_iff.mpr ⟨hC, fun x hxC y hyU n γ h0 hlast hpath hedge ↦
      asympEq_vertexWeight_of_communicates_realTransMat hg.isWeighted hg.isLocallyFinite
        (hessC.isIrreducibleClass.communicates hxC (hessC.isClosedStateSet.mem_of_reaches hxC
          ((reaches_realTransMat_iff_exists_graphPath hg.isWeighted hg.isLocallyFinite hyU).mpr
            ⟨n, γ, h0, hlast, hpath, hedge⟩)))⟩)
  exact ⟨hess, (hess.isRecurrentClass_iff_exists_greenLim_eq_top hg hEx).mp hrec⟩

/-- Universal quantifier form of `IsStronglyConnectedComponent.isRecurrentClass_iff`. -/
theorem IsStronglyConnectedComponent.isRecurrentClass_iff_forall
    [Countable V] [Nontrivial V] {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) {C : Set V}
    (hC : IsStronglyConnectedComponent b Set.univ C) :
    IsRecurrentClass (realTransMat b Set.univ) C ↔
      IsEssentialComponent b Set.univ C ∧ ∀ a ∈ C, greenLim b Kseq a = ⊤ :=
  (hC.isRecurrentClass_iff hg hEx).trans <| and_congr_right fun hess ↦
    (hess.isRecurrentClass_iff_exists_greenLim_eq_top hg hEx).symm.trans
      (hess.isRecurrentClass_iff_forall_greenLim_eq_top hg hEx)

/-- Strongly connected `C` is transient iff non-essential or `greenLim b Kseq a < ⊤` somewhere. -/
theorem IsStronglyConnectedComponent.isTransientClass_iff
    [Countable V] [Nontrivial V] {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) {C : Set V}
    (hC : IsStronglyConnectedComponent b Set.univ C) :
    IsTransientClass (realTransMat b Set.univ) C ↔
      ¬ IsEssentialComponent b Set.univ C ∨ ∃ a ∈ C, greenLim b Kseq a < ⊤ := by
  obtain ⟨hirr, _⟩ := (isStronglyConnectedComponent_iff_isIrreducibleClass_and_subset
    hg.isWeighted hg.isLocallyFinite).mp hC
  rw [isTransientClass_iff_not_isRecurrentClass hg hirr, hC.isRecurrentClass_iff_forall hg hEx]
  by_cases hess : IsEssentialComponent b Set.univ C
  · simp only [hess, true_and, not_true_eq_false, false_or]; push Not; simp_rw [lt_top_iff_ne_top]
  · simp [hess]

/-- Universal quantifier form of `IsStronglyConnectedComponent.isTransientClass_iff`. -/
theorem IsStronglyConnectedComponent.isTransientClass_iff_forall
    [Countable V] [Nontrivial V] {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) {C : Set V}
    (hC : IsStronglyConnectedComponent b Set.univ C) :
    IsTransientClass (realTransMat b Set.univ) C ↔
      ¬ IsEssentialComponent b Set.univ C ∨ ∀ a ∈ C, greenLim b Kseq a < ⊤ := by
  rw [hC.isTransientClass_iff hg hEx]
  by_cases hess : IsEssentialComponent b Set.univ C
  · simp only [hess, not_true_eq_false, false_or]
    exact (hess.isTransientClass_iff_exists_greenLim_lt_top hg hEx).symm.trans
      (hess.isTransientClass_iff_forall_greenLim_lt_top hg hEx)
  · simp [hess]

/-- `a` is recurrent on `V` iff `a` lies in an essential component and `greenLim b Kseq a = ⊤`. -/
theorem isRecurrentVertex_univ_iff [Countable V] [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) (a : V) :
    IsRecurrentVertex b Set.univ a ↔
      ∃ C, IsEssentialComponent b Set.univ C ∧ a ∈ C ∧ greenLim b Kseq a = ⊤ :=
  ⟨fun hrec ↦ by
    obtain ⟨C, hC, haC⟩ := exists_isEssentialComponent_of_isRecurrentVertex hg (Set.mem_univ a) hrec
    exact ⟨C, hC, haC, greenLim_eq_top_of_isRecurrentVertex hg hEx hrec⟩,
   fun ⟨C, hC, haC, htop⟩ ↦ isRecurrentVertex_iff.mpr
    (((hC.isRecurrentClass_iff_exists_greenLim_eq_top hg hEx).mpr ⟨a, haC, htop⟩).isRecurrentState
      haC)⟩

/-- `a` is transient on `V` iff `a` lies in no essential component or `greenLim b Kseq a < ⊤`. -/
theorem isTransientVertex_univ_iff [Countable V] [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) (a : V) :
    IsTransientVertex b Set.univ a ↔
      (∀ C, IsEssentialComponent b Set.univ C → a ∉ C) ∨ greenLim b Kseq a < ⊤ := by
  rw [isTransientVertex_iff_not_isRecurrentVertex, isRecurrentVertex_univ_iff hg hEx a]
  by_cases hex : ∃ C, IsEssentialComponent b Set.univ C ∧ a ∈ C
  · rcases hex with ⟨C₀, hC₀, haC₀⟩
    have hnot_all : ¬ ∀ C, IsEssentialComponent b Set.univ C → a ∉ C := fun h ↦ h C₀ hC₀ haC₀
    simp only [hnot_all, false_or, lt_top_iff_ne_top]
    exact ⟨fun hnot htop ↦ hnot ⟨C₀, hC₀, haC₀, htop⟩, fun hne ⟨_, _, _, htop⟩ ↦ hne htop⟩
  · push Not at hex; exact ⟨fun _ ↦ .inl hex, fun _ ⟨C, hC, haC, _⟩ ↦ hex C hC haC⟩
end Characterizations
end Papers.arxiv_2406_17344
end
