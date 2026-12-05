module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ganeshbabu, G. Arunkumar, "On the
   spectrum of generalized H-join operation constrained by indexing maps -- I",
   arXiv:2402.10557, https://arxiv.org/abs/2402.10557. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10557.Defs
public import Papers.arxiv_2402_10557.DeterminantFormula
public import Papers.arxiv_2402_10557.GeneralizedJoin
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples (`Examples 1–5`) for $H_m$-Joins and $H$-Generalized Joins

Formalizes Examples 1–5 (`fig:figure-3`, `fig:figure-4`, and remarks) from R. Ganeshbabu and
G. Arunkumar, `arXiv:2402.10557`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence
* Ex. 1 (`L323–388`, `fig:figure-3`): `ex1BaseP4`, `ex1BaseDisc`, `ex1BaseDiscIso`,
  `ex1GraphsP4`, `ex1GraphsTikZ`, `ex1Index`, `ex1_ne_subst`, `ex1_eq_disconnected_join`,
  `ex1_tikz_eq_disconnected_join`, `ex1_no_block0_block1_edges`, `ex1_cross_edges`.
* Ex. 2 (`L490–507`): `ex2H`, `ex2G`, `ex2I`, `ex2Equiv`, `ex2ExpectedMatrix`, `ex2_adjMatrix`,
  `ex2_offdiag_not_allOnes`.
* Ex. 3 & Remark (`L871–957`): `ex3H`, `ex3G`, `ex3I`, `ex3_phi0`, `ex3_phi1`, `ex3_gamma0`,
  `ex3_gamma1`, `ex3_ratMainFuncDiag0`–`1`, `ex3_charpoly`, `ex3_one_isEMain`,
  `ex3_neg_one_isENonMain`, `ex3_four_isEMain_G1`, `ex3_neg_one_isEMain_G1`,
  `ex3_neg_one_carried_multiplicity`.
* Ex. 4 & Remark (`L959–1094`): `ex4H`, `ex4G`, `ex4I`, `ex4Equiv`, `ex4ExpectedMatrix`,
  `ex4_adjMatrix`, `ex4_phi0`–`2`, `ex4_gamma0`–`2`, `ex4_ratMainFuncDiag0`–`2`, `ex4_charpoly`,
  `ex4_all_G0_G1_main`, `ex4_all_G2_main`, `ex4_zero_mem_spectrum`,
  `ex4_zero_carried_multiplicity`.
* Ex. 5 (`L1239–1311`, `fig:figure-4`): `ex5S`, `ex5Index`, `ex5_hGenJoin_eq_hmJoin`,
  `ex5_cross_edges`.

## Formalization Notes
* `L346–348` (`fig:figure-3`), `L1263–1265` (`fig:figure-4`): TikZ draws $K_{1,3}$ on block 2
  while prose/captions write $P_4$; both variants are formalized.
* `L919–920`: $\Gamma_2$ prints `x` for $\lambda$. `L960`: lists $I_1,\dots,I_4$ for $H=P_3$.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2402_10557

/-! ### Private spectral and determinant helpers -/

section Helpers

private noncomputable abbrev qRat : ℚ[X] →+* RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ)
private lemma qRat_ne_zero {d : ℚ[X]} (c : ℚ) (hc : d.eval c ≠ 0) : qRat d ≠ 0 :=
  RatFunc.algebraMap_ne_zero fun h ↦ hc (by simp [h])
private lemma qRat_cancel2 {a b : ℚ[X]} (ha : qRat a ≠ 0) : qRat (a * b) * (qRat a)⁻¹ = qRat b :=
  by rw [map_mul, mul_comm (qRat a), mul_assoc, mul_inv_cancel₀ ha, mul_one]
private lemma qRat_cancel2_r {a b : ℚ[X]} (hb : qRat b ≠ 0) :
    qRat (a * b) * (qRat b)⁻¹ = qRat a := by rw [mul_comm a b, qRat_cancel2 hb]
private lemma qRat_cancel3 {a b c : ℚ[X]} (hb : qRat b ≠ 0) :
    qRat (a * b * c) * (qRat b)⁻¹ = qRat (a * c) := by
  rw [mul_assoc a b c, mul_comm b c, ← mul_assoc a c b, qRat_cancel2_r hb]
private lemma adjMat_eq_of_eq {V : Type*} {G₁ G₂ : SimpleGraph V} (R : Type*) [Zero R] [One R]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.adjMatrix R = G₂.adjMatrix R := by
  ext u v; rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]; simp [h]
private lemma charpoly_real_of_rat {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {p : ℚ[X]} (hp : (G.adjMatrix ℚ).charpoly = p) :
    (G.adjMatrix ℝ).charpoly = p.map (algebraMap ℚ ℝ) := by
  have hmap : (G.adjMatrix ℚ).map (algebraMap ℚ ℝ) = G.adjMatrix ℝ := by
    ext u v; by_cases h : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, h]
  rw [← hmap, Matrix.charpoly_map, hp]
private lemma map_mul_rh {a b c R S : Type*} [Fintype b] [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (A : Matrix a b R) (B : Matrix b c R) : (A * B).map f = A.map f * B.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
private lemma map_add_rh {a b R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S)
    (A B : Matrix a b R) : (A + B).map f = A.map f + B.map f := by ext i j; simp [map_add]
private lemma map_sub_rh {a b R S : Type*} [Ring R] [Ring S] (f : R →+* S) (A B : Matrix a b R) :
    (A - B).map f = A.map f - B.map f := by ext i j; simp [map_sub]
private lemma map_smul_rh {a b R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : R)
    (A : Matrix a b R) : (c • A).map f = f c • A.map f := by ext i j; simp [map_mul]
private lemma map_one_rh {a R S : Type*} [DecidableEq a] [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) : (1 : Matrix a a R).map f = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
private lemma ne_zero_of_apply {α R : Type*} [Zero R] {f : α → R} (a : α) (ha : f a ≠ 0) :
    f ≠ 0 := fun h ↦ ha (congrFun h a)
private lemma ratMainFuncDiag_eq_of_poly {V κ : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℚ} {E : Matrix V κ ℚ} {d : ℚ[X]} (c : ℚ) (hc : d.eval c ≠ 0)
    {W₀ : Matrix V κ ℚ[X]} {N : Matrix κ κ ℚ[X]} (hW : M.charmatrix * W₀ = d • E.map Polynomial.C)
    (hN : (E.map Polynomial.C)ᵀ * W₀ = N) : ratMainFuncDiag M E = (qRat d)⁻¹ • N.map qRat := by
  have hd' := qRat_ne_zero c hc
  have hcm : M.charmatrix.map qRat = (RatFunc.X : RatFunc ℚ) • 1 - M.map RatFunc.C := by
    ext i j; by_cases hij : i = j <;>
      simp [hij, Matrix.charmatrix_apply_eq, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hE : (E.map Polynomial.C).map qRat = E.map (RatFunc.C : ℚ →+* RatFunc ℚ) := by
    ext i j; simp [RatFunc.algebraMap_C]
  have hW' : ((RatFunc.X : RatFunc ℚ) • 1 - M.map (RatFunc.C : ℚ →+* RatFunc ℚ)) *
      ((qRat d)⁻¹ • W₀.map qRat) = E.map (RatFunc.C : ℚ →+* RatFunc ℚ) := by
    rw [← hcm, Matrix.mul_smul, ← map_mul_rh qRat, hW]
    ext i j; simp [← mul_assoc, inv_mul_cancel₀ hd', RatFunc.algebraMap_C]
  have hsc := scalarMainFunc_eq_mul_of_isUnit
    (Vmat := E.map (RatFunc.C : ℚ →+* RatFunc ℚ)) (isUnit_ratFuncCharmatrix M) hW'
  change ratMainFunc M E E = _; rw [ratMainFunc_def]; rw [scalarMainFunc_def] at hsc
  rw [hsc, Matrix.mul_smul, ← hE, ← Matrix.transpose_map, ← map_mul_rh qRat, hN]
private lemma hmJoinTildeRat_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {K : Type*}
    [Field K] (H : SimpleGraph ι) [DecidableRel H.Adj] (M : ∀ i, Matrix (V i) (V i) K)
    (E : ∀ i, Matrix (V i) κ K) (i j : ι) (a b : κ) :
    hmJoinTildeRat H M E ⟨i, a⟩ ⟨j, b⟩ = if i = j then (if a = b then 1 else 0)
      else -(RatFunc.C : K →+* RatFunc K) (H.adjMatrix K i j) *
        ratMainFuncDiag (M i) (E i) a b := by
  change blockWeightJoinTildeRat (H.adjMatrix K) M E ⟨i, a⟩ ⟨j, b⟩ = _
  rw [blockWeightJoinTildeRat_def, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
    ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single i]
  · simp only [Matrix.blockDiagonal'_apply_eq, Matrix.map_apply, joinWeightLift_apply]
    rw [Finset.sum_eq_single b]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, mul_comm]
    · exact fun _ _ hcb ↦ by simp [hcb]
    · exact fun hm ↦ absurd (Finset.mem_univ b) hm
  · exact fun _ _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm, zero_mul]
  · exact fun hm ↦ absurd (Finset.mem_univ i) hm
private lemma det_fromBlocks_smul_poly {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (B : Matrix m n (RatFunc ℚ)) (C : Matrix n m (RatFunc ℚ))
    {M : Matrix n n (RatFunc ℚ)} (hCB : C * B = M) (d : ℚ[X]) (P : Matrix n n ℚ[X])
    (hP : qRat d • (1 - M) = P.map qRat) :
    (qRat d) ^ Fintype.card n * (Matrix.fromBlocks 1 B C 1).det = qRat P.det := by
  rw [det_fromBlocks_topLeft_unit (isUnit_one : IsUnit (1 : Matrix m m _))]
  simp only [Matrix.det_one, one_mul, inv_one, Matrix.mul_one, hCB]
  rw [← Matrix.det_smul, hP]; exact (RingHom.map_det qRat P).symm
private lemma charpoly_hmJoin_rat_of_tilde {ι κ : Type*} {V : ι → Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : SimpleGraph ι) (G : ∀ i, SimpleGraph (V i)) (I : ∀ i, V i → κ) [DecidableRel H.Adj]
    [∀ i, DecidableRel (G i).Adj] {d : ℚ[X]} (c : ℚ) (hc : d.eval c ≠ 0) {k : ℕ}
    {P target : ℚ[X]} (hdet : (qRat d) ^ k * (hmJoinTildeRat H (fun i ↦ (G i).adjMatrix ℚ)
      (fun i ↦ indexingMatrix (I i) ℚ)).det = qRat P)
    (hprod : (∏ i, ((G i).adjMatrix ℚ).charpoly) * P = d ^ k * target) :
    ((hmJoin H G I).adjMatrix ℚ).charpoly = target := by
  have hfull := congrArg (fun z ↦ (qRat d) ^ k * z) (hmJoin_charpoly_ratFunc (K := ℚ) H G I)
  rw [det_ratFuncCharmatrix] at hfull
  have hmul : (qRat d) ^ k * qRat ((hmJoin H G I).adjMatrix ℚ).charpoly =
      (qRat d) ^ k * qRat target := by
    calc (qRat d) ^ k * qRat ((hmJoin H G I).adjMatrix ℚ).charpoly
        = (∏ i, qRat ((G i).adjMatrix ℚ).charpoly) * ((qRat d) ^ k * (hmJoinTildeRat H
            (fun i ↦ (G i).adjMatrix ℚ) (fun i ↦ indexingMatrix (I i) ℚ)).det) := by
          rw [hfull]; ring
      _ = qRat ((∏ i, ((G i).adjMatrix ℚ).charpoly) * P) := by rw [hdet, map_mul, map_prod]
      _ = (qRat d) ^ k * qRat target := by rw [hprod, map_mul, map_pow]
  exact IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    (mul_left_cancel₀ (pow_ne_zero k (qRat_ne_zero c hc)) hmul)
private lemma count_roots_adj_real {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℝ) (k : ℕ) (q : ℝ[X])
    (hp : (G.adjMatrix ℝ).charpoly = (Polynomial.X - Polynomial.C r) ^ k * q) (hq : q.eval r ≠ 0) :
    (G.adjMatrix ℝ).charpoly.roots.count r = k := by
  have hq0 : q ≠ 0 := fun h ↦ hq (by simp [h])
  have hr : r ∉ q.roots := by rw [Polynomial.mem_roots hq0, Polynomial.IsRoot.def]; exact hq
  rw [hp, Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r)) hq0),
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.count_add, Multiset.count_nsmul,
    Multiset.count_singleton_self, mul_one, Multiset.count_eq_zero.mpr hr, add_zero]
private lemma charpoly_starGraph_fin_four (R : Type*) [CommRing R] :
    ((SimpleGraph.starGraph (0 : Fin 4)).adjMatrix R).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 3) := by
  let e : SimpleGraph.starGraph (0 : Fin 4) ≃g
      (⊥ : SimpleGraph Unit).join (⊥ : SimpleGraph (Fin 3)) :=
    { toFun := fun | 0 => .inl () | 1 => .inr 0 | 2 => .inr 1 | 3 => .inr 2
      invFun := fun | .inl _ => 0 | .inr 0 => 1 | .inr 1 => 2 | .inr 2 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨⟩ | j <;> [rfl; fin_cases j <;> rfl]
      map_rel_iff' := fun {a b} ↦ by
        fin_cases a <;> fin_cases b <;> simp [SimpleGraph.starGraph_adj, SimpleGraph.join_adj] }
  rw [SimpleGraph.Iso.charpoly_adjMatrix_eq e, SimpleGraph.charpoly_adjMatrix_join_bot_bot]
  norm_num

end Helpers

/-! ### 1. Example 1 and `fig:figure-3` (`main.tex` L323–388) -/

section Example1

/-- Base path graph $P_4$ for Example 1 (`main.tex` L324). -/
def ex1BaseP4 : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4
/-- Definitional expansion of `ex1BaseP4`. -/
theorem ex1BaseP4_def : ex1BaseP4 = SimpleGraph.pathGraph 4 := by rfl
/-- Disconnected base graph $K_1 \sqcup P_3$ on `Fin 4` (`1--2`, `2--3`, `main.tex` L388). -/
def ex1BaseDisc : SimpleGraph (Fin 4) where
  Adj u v := (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
  loopless := ⟨by rintro u (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h⟩
/-- Adjacency characterization for `ex1BaseDisc`. -/
@[simp] theorem ex1BaseDisc_adj (u v : Fin 4) : ex1BaseDisc.Adj u v ↔
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by rfl
/-- Decidability of adjacency in `ex1BaseDisc`. -/
instance instDecidableRelEx1BaseDiscAdj : DecidableRel ex1BaseDisc.Adj := fun u v ↦
  decidable_of_iff ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
    (ex1BaseDisc_adj u v).symm
/-- Graph isomorphism `ex1BaseDisc ≃g (⊥ : SimpleGraph (Fin 1)) ⊕g pathGraph 3`. -/
def ex1BaseDiscIso : ex1BaseDisc ≃g (⊥ : SimpleGraph (Fin 1)) ⊕g SimpleGraph.pathGraph 3 where
  toFun := fun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inr 1 | 3 => .inr 2
  invFun := fun | .inl _ => 0 | .inr 0 => 1 | .inr 1 => 2 | .inr 2 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv y := by rcases y with a | b <;> [fin_cases a; fin_cases b] <;> rfl
  map_rel_iff' {x y} := by fin_cases x <;> fin_cases y <;> simp [SimpleGraph.pathGraph_adj]
/-- Vertex type family `{K_3, P_4/K_{1,3}, C_5, K_{3,3}}` in Example 1. -/
abbrev ex1V : Fin 4 → Type | 0 => Fin 3 | 1 => Fin 4 | 2 => Fin 5 | 3 => Fin 3 ⊕ Fin 3
/-- `Fintype` instance for `ex1V i`. -/
instance instFintypeEx1V : ∀ i : Fin 4, Fintype (ex1V i)
  | 0 => inferInstance | 1 => inferInstance | 2 => inferInstance | 3 => inferInstance
/-- `DecidableEq` instance for `ex1V i`. -/
instance instDecidableEqEx1V : ∀ i : Fin 4, DecidableEq (ex1V i)
  | 0 => inferInstance | 1 => inferInstance | 2 => inferInstance | 3 => inferInstance
/-- Component graphs `{K_3, P_4, C_5, K_{3,3}}` in Example 1 prose (`main.tex` L324). -/
def ex1GraphsP4 : ∀ i : Fin 4, SimpleGraph (ex1V i)
  | 0 => ⊤ | 1 => SimpleGraph.pathGraph 4 | 2 => SimpleGraph.cycleGraph 5
  | 3 => completeBipartiteGraph (Fin 3) (Fin 3)
/-- Component graphs `{K_3, K_{1,3}, C_5, K_{3,3}}` in TikZ `fig:figure-3` (`L346–348`). -/
def ex1GraphsTikZ : ∀ i : Fin 4, SimpleGraph (ex1V i)
  | 0 => ⊤ | 1 => SimpleGraph.starGraph (0 : Fin 4) | 2 => SimpleGraph.cycleGraph 5
  | 3 => completeBipartiteGraph (Fin 3) (Fin 3)
/-- Indexing maps `ex1Index` from `fig:figure-3` (`main.tex` L333–370). -/
def ex1Index : ∀ i : Fin 4, ex1V i → Fin 5
  | 0 => ![0, 0, 0] | 1 => ![1, 1, 2, 4] | 2 => ![4, 1, 2, 0, 3]
  | 3 => Sum.elim ![3, 3, 4] ![3, 3, 0]
/-- The $(P_4)_5$-join differs from `ex1BaseP4.subst ex1GraphsP4` (`main.tex` L388). -/
theorem ex1_ne_subst : hmJoin ex1BaseP4 ex1GraphsP4 ex1Index ≠ ex1BaseP4.subst ex1GraphsP4 := by
  intro h
  have hadj : (ex1BaseP4.subst ex1GraphsP4).Adj ⟨0, 0⟩ ⟨1, 0⟩ := by
    rw [SimpleGraph.subst_adj_mk_of_ne (by decide)]; simp [ex1BaseP4_def, SimpleGraph.pathGraph_adj]
  rw [← h, hmJoin_adj_mk_of_ne (by decide)] at hadj
  have h01 : ex1Index 0 0 = ex1Index 1 0 := hadj.2; simp [ex1Index] at h01
private lemma ex1_hmJoin_eq_disc (G : ∀ i : Fin 4, SimpleGraph (ex1V i)) :
    hmJoin ex1BaseP4 G ex1Index = hmJoin ex1BaseDisc G ex1Index := by
  ext ⟨i, u⟩ ⟨j, v⟩; by_cases hij : i = j
  · subst hij; simp only [hmJoin_adj_mk_same]
  · rw [hmJoin_adj_mk_of_ne hij, hmJoin_adj_mk_of_ne hij]
    fin_cases i <;> fin_cases j <;>
      simp only [ex1BaseP4_def, SimpleGraph.pathGraph_adj, ex1BaseDisc_adj]
    all_goals first | exact absurd rfl hij | (fin_cases u <;> fin_cases v <;> decide)
/-- Example 1 (`P_4` prose variant) equals the $(K_1 \sqcup P_3)_5$-join (`main.tex` L388). -/
theorem ex1_eq_disconnected_join :
    hmJoin ex1BaseP4 ex1GraphsP4 ex1Index = hmJoin ex1BaseDisc ex1GraphsP4 ex1Index :=
  ex1_hmJoin_eq_disc ex1GraphsP4
/-- Example 1 (`K_{1,3}` TikZ variant) equals the $(K_1 \sqcup P_3)_5$-join. -/
theorem ex1_tikz_eq_disconnected_join :
    hmJoin ex1BaseP4 ex1GraphsTikZ ex1Index = hmJoin ex1BaseDisc ex1GraphsTikZ ex1Index :=
  ex1_hmJoin_eq_disc ex1GraphsTikZ
/-- No vertex of block 0 is adjacent to any vertex of block 1 (`main.tex` L388). -/
theorem ex1_no_block0_block1_edges (G : ∀ i : Fin 4, SimpleGraph (ex1V i))
    (u : ex1V 0) (v : ex1V 1) : ¬ (hmJoin ex1BaseP4 G ex1Index).Adj ⟨0, u⟩ ⟨1, v⟩ := by
  rw [hmJoin_adj_mk_of_ne (by decide)]; rintro ⟨_, hI⟩
  fin_cases u <;> fin_cases v <;> simp [ex1Index] at hI
/-- Inter-block blue edges in `fig:figure-3` (`main.tex` L361–364, L377–380). -/
theorem ex1_cross_edges (G : ∀ i : Fin 4, SimpleGraph (ex1V i)) :
    (∀ (u : ex1V 1) (v : ex1V 2), (hmJoin ex1BaseP4 G ex1Index).Adj ⟨1, u⟩ ⟨2, v⟩ ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 1) ∨ (u = 2 ∧ v = 2) ∨ (u = 3 ∧ v = 0)) ∧
    (∀ (u : ex1V 2) (v : ex1V 3), (hmJoin ex1BaseP4 G ex1Index).Adj ⟨2, u⟩ ⟨3, v⟩ ↔
      (u = 4 ∧ (v = .inl 0 ∨ v = .inl 1 ∨ v = .inr 0 ∨ v = .inr 1)) ∨
        (u = 3 ∧ v = .inr 2) ∨ (u = 0 ∧ v = .inl 2)) := by
  constructor <;> intro u v <;> rw [hmJoin_adj_mk_of_ne (by decide)]
  · have hH : ex1BaseP4.Adj 1 2 := by simp [ex1BaseP4_def, SimpleGraph.pathGraph_adj]
    simp only [hH, true_and]; fin_cases u <;> fin_cases v <;> decide
  · have hH : ex1BaseP4.Adj 2 3 := by simp [ex1BaseP4_def, SimpleGraph.pathGraph_adj]
    simp only [hH, true_and]; fin_cases u <;> rcases v with v | v <;> fin_cases v <;> decide

end Example1

/-! ### 2. Example 2 (`main.tex` L490–502) -/

section Example2

/-- Base graph $H = K_2$ for Example 2 (`main.tex` L490). -/
abbrev ex2H : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)
/-- Vertex type family `{Fin 3, Fin 4}` for $P_3$ and $P_4$ in Example 2. -/
abbrev ex2V : Fin 2 → Type | 0 => Fin 3 | 1 => Fin 4
/-- `Fintype` instance for `ex2V i`. -/
instance instFintypeEx2V : ∀ i : Fin 2, Fintype (ex2V i) | 0 => inferInstance | 1 => inferInstance
/-- `DecidableEq` instance for `ex2V i`. -/
instance instDecidableEqEx2V : ∀ i : Fin 2, DecidableEq (ex2V i)
  | 0 => inferInstance | 1 => inferInstance
/-- Component graphs `G_0 = P_3`, `G_1 = P_4` for Example 2. -/
def ex2G : ∀ i : Fin 2, SimpleGraph (ex2V i)
  | 0 => SimpleGraph.pathGraph 3 | 1 => SimpleGraph.pathGraph 4
/-- Decidability of adjacency in `ex2G i`. -/
instance instDecidableRelEx2GAdj : ∀ i : Fin 2, DecidableRel (ex2G i).Adj
  | 0 => inferInstanceAs (DecidableRel (SimpleGraph.pathGraph 3).Adj)
  | 1 => inferInstanceAs (DecidableRel (SimpleGraph.pathGraph 4).Adj)
/-- Indexing maps `I_0 = ![0, 0, 1]`, `I_1 = ![0, 0, 0, 1]` for Example 2 (`main.tex` L490). -/
def ex2I : ∀ i : Fin 2, ex2V i → Fin 2 | 0 => ![0, 0, 1] | 1 => ![0, 0, 0, 1]
/-- Ordered vertex bijection `(Σ i : Fin 2, ex2V i) ≃ Fin 7` (`main.tex` L478, L490). -/
def ex2Equiv : (Σ i : Fin 2, ex2V i) ≃ Fin 7 where
  toFun := fun | ⟨0, u⟩ => ⟨u.val, by omega⟩ | ⟨1, v⟩ => ⟨3 + v.val, by omega⟩
  invFun k := if h : k.val < 3 then ⟨0, ⟨k.val, h⟩⟩ else ⟨1, ⟨k.val - 3, by omega⟩⟩
  left_inv x := by rcases x with ⟨i, u⟩; fin_cases i <;> fin_cases u <;> rfl
  right_inv k := by fin_cases k <;> rfl
/-- Explicit $7 \times 7$ adjacency matrix printed in Example 2 (`main.tex` L492–502). -/
def ex2ExpectedMatrix : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun i ↦ match i with
  | 0 => ![0, 1, 0, 1, 1, 1, 0] | 1 => ![1, 0, 1, 1, 1, 1, 0] | 2 => ![0, 1, 0, 0, 0, 0, 1]
  | 3 => ![1, 1, 0, 0, 1, 0, 0] | 4 => ![1, 1, 0, 1, 0, 1, 0] | 5 => ![1, 1, 0, 0, 1, 0, 1]
  | 6 => ![0, 0, 1, 0, 0, 1, 0]
/-- Verification of the explicit $7 \times 7$ adjacency matrix in Example 2 (`L492–502`). -/
theorem ex2_adjMatrix : Matrix.reindex ex2Equiv ex2Equiv ((hmJoin ex2H ex2G ex2I).adjMatrix ℤ) =
    ex2ExpectedMatrix := by ext i j; fin_cases i <;> fin_cases j <;> decide
/-- Remark (`main.tex` L505–507): off-diagonal blocks of Example 2 are not all-one matrices. -/
theorem ex2_offdiag_not_allOnes :
    (hmJoin ex2H ex2G ex2I).adjMatrix ℤ ⟨0, 0⟩ ⟨1, 0⟩ = 1 ∧
      (hmJoin ex2H ex2G ex2I).adjMatrix ℤ ⟨0, 0⟩ ⟨1, 3⟩ = 0 := by decide

end Example2

/-! ### 3. Example 3 and Spectral Multiplicity Remark (`main.tex` L871–957) -/

section Example3

/-- Base graph $P_2$ (`K_2`) for Example 3 (`main.tex` L872). -/
abbrev ex3H : SimpleGraph (Fin 2) := SimpleGraph.pathGraph 2
/-- Vertex type family `{Fin 2, Fin 5}` for $K_2$ and $K_5$ in Example 3. -/
abbrev ex3V : Fin 2 → Type | 0 => Fin 2 | 1 => Fin 5
/-- `Fintype` instance for `ex3V i`. -/
instance instFintypeEx3V : ∀ i : Fin 2, Fintype (ex3V i) | 0 => inferInstance | 1 => inferInstance
/-- `DecidableEq` instance for `ex3V i`. -/
instance instDecidableEqEx3V : ∀ i : Fin 2, DecidableEq (ex3V i)
  | 0 => inferInstance | 1 => inferInstance
/-- Component graphs $G_0 = K_2$, $G_1 = K_5$ for Example 3 (`main.tex` L872). -/
def ex3G : ∀ i : Fin 2, SimpleGraph (ex3V i)
  | 0 => SimpleGraph.completeGraph (Fin 2) | 1 => SimpleGraph.completeGraph (Fin 5)
/-- Decidability of adjacency in `ex3G i`. -/
instance instDecidableRelEx3GAdj : ∀ i : Fin 2, DecidableRel (ex3G i).Adj
  | 0 => inferInstanceAs (DecidableRel (SimpleGraph.completeGraph (Fin 2)).Adj)
  | 1 => inferInstanceAs (DecidableRel (SimpleGraph.completeGraph (Fin 5)).Adj)
/-- Indexing maps `I_0 = ![0, 0]`, `I_1 = ![0, 0, 0, 1, 1]` for Example 3 (`L900–909`). -/
def ex3I : ∀ i : Fin 2, ex3V i → Fin 2 | 0 => ![0, 0] | 1 => ![0, 0, 0, 1, 1]
private lemma ex3G_adj0 (R : Type*) [Zero R] [One R] :
    (ex3G 0).adjMatrix R = (⊤ : SimpleGraph (Fin 2)).adjMatrix R :=
  adjMat_eq_of_eq R (SimpleGraph.completeGraph_eq_top (V := Fin 2))
private lemma ex3G_adj1 (R : Type*) [Zero R] [One R] :
    (ex3G 1).adjMatrix R = (⊤ : SimpleGraph (Fin 5)).adjMatrix R :=
  adjMat_eq_of_eq R (SimpleGraph.completeGraph_eq_top (V := Fin 5))
private lemma ex3_phi0_gen (R : Type*) [CommRing R] :
    ((ex3G 0).adjMatrix R).charpoly = Polynomial.X ^ 2 - 1 := by
  rw [ex3G_adj0, SimpleGraph.charpoly_adjMatrix_top]; norm_num; ring
private lemma ex3_phi1_gen (R : Type*) [CommRing R] :
    ((ex3G 1).adjMatrix R).charpoly = (Polynomial.X - 4) * (Polynomial.X + 1) ^ 4 := by
  rw [ex3G_adj1, SimpleGraph.charpoly_adjMatrix_top]; norm_num
/-- Characteristic polynomial $\phi_1(\lambda) = \lambda^2 - 1$ of $K_2$ (`main.tex` L911). -/
theorem ex3_phi0 : ((ex3G 0).adjMatrix ℝ).charpoly = Polynomial.X ^ 2 - 1 := ex3_phi0_gen ℝ
/-- Characteristic polynomial $\phi_2(\lambda) = (\lambda - 4)(\lambda + 1)^4$ of $K_5$ (`L911`).
-/
theorem ex3_phi1 :
    ((ex3G 1).adjMatrix ℝ).charpoly = (Polynomial.X - 4) * (Polynomial.X + 1) ^ 4 := ex3_phi1_gen ℝ
/-- Main function matrix $\Gamma_1$ of $(K_2, I_0)$ over `RatFunc ℚ` (`main.tex` L915–918). -/
noncomputable def ex3_gamma0 : Matrix (Fin 2) (Fin 2) (RatFunc ℚ) :=
  let d : RatFunc ℚ := (RatFunc.X : RatFunc ℚ) ^ 2 - 1
  Matrix.of fun i j ↦ match i, j with | 0, 0 => (2 * (RatFunc.X : RatFunc ℚ) + 2) / d | _, _ => 0
/-- Main function matrix $\Gamma_2$ of $(K_5, I_1)$ over `RatFunc ℚ` (`L918–921`, `x` → `\lambda`).
-/
noncomputable def ex3_gamma1 : Matrix (Fin 2) (Fin 2) (RatFunc ℚ) :=
  let x : RatFunc ℚ := (RatFunc.X : RatFunc ℚ); let d : RatFunc ℚ := (x - 4) * (x + 1)
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (3 * (x - 1)) / d | 0, 1 => 6 / d | 1, 0 => 6 / d | 1, 1 => (2 * (x - 2)) / d
private noncomputable def ex3d0 : ℚ[X] := Polynomial.X ^ 2 - 1
private noncomputable def ex3d1 : ℚ[X] := (Polynomial.X - 4) * (Polynomial.X + 1)
private noncomputable def ex3N0 : Matrix (Fin 2) (Fin 2) ℚ[X] :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 * Polynomial.X + 2 | _, _ => 0
private noncomputable def ex3N1 : Matrix (Fin 2) (Fin 2) ℚ[X] := Matrix.of fun i j ↦ match i, j with
  | 0, 0 => 3 * (Polynomial.X - 1) | 0, 1 => 6 | 1, 0 => 6 | 1, 1 => 2 * (Polynomial.X - 2)
private lemma ex3_gamma0_eq : ex3_gamma0 = (qRat ex3d0)⁻¹ • ex3N0.map qRat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex3_gamma0, ex3d0, ex3N0, div_eq_mul_inv, RatFunc.algebraMap_X, map_ofNat]; ring
private lemma ex3_gamma1_eq : ex3_gamma1 = (qRat ex3d1)⁻¹ • ex3N1.map qRat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex3_gamma1, ex3d1, ex3N1, div_eq_mul_inv, RatFunc.algebraMap_X, map_ofNat] <;> ring
/-- Verification of `ratMainFuncDiag` for $(K_2, I_0)$ (`ex3_gamma0`). -/
theorem ex3_ratMainFuncDiag0 :
    ratMainFuncDiag ((ex3G 0).adjMatrix ℚ) (indexingMatrix (ex3I 0) ℚ) = ex3_gamma0 := by
  let W₀ : Matrix (Fin 2) (Fin 2) ℚ[X] :=
    Matrix.of fun _ j ↦ match j with | 0 => Polynomial.X + 1 | 1 => 0
  rw [ex3_gamma0_eq, ex3G_adj0]
  refine ratMainFuncDiag_eq_of_poly 0 (by norm_num [ex3d0]) (W₀ := W₀) ?_ ?_ <;>
    (refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [W₀, ex3d0, ex3N0,
      ex3I, Matrix.mul_apply, Matrix.charmatrix_apply, indexingMatrix_apply] <;> ring)
/-- Verification of `ratMainFuncDiag` for $(K_5, I_1)$ (`ex3_gamma1`). -/
theorem ex3_ratMainFuncDiag1 :
    ratMainFuncDiag ((ex3G 1).adjMatrix ℚ) (indexingMatrix (ex3I 1) ℚ) = ex3_gamma1 := by
  let W₀ : Matrix (Fin 5) (Fin 2) ℚ[X] := Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 1, 0 | 2, 0 => Polynomial.X - 1 | 3, 0 | 4, 0 => 3
    | 0, 1 | 1, 1 | 2, 1 => 2 | 3, 1 | 4, 1 => Polynomial.X - 2
  rw [ex3_gamma1_eq, ex3G_adj1]
  refine ratMainFuncDiag_eq_of_poly 0 (by norm_num [ex3d1]) (W₀ := W₀) ?_ ?_ <;>
    (refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [W₀, ex3d1, ex3N1,
      ex3I, Matrix.mul_apply, Fin.sum_univ_five, Matrix.charmatrix_apply, indexingMatrix_apply] <;>
      ring)
private lemma ex3_charpoly_rat : ((hmJoin ex3H ex3G ex3I).adjMatrix ℚ).charpoly =
    (Polynomial.X + 2) * (Polynomial.X - 5) * (Polynomial.X - 1) * (Polynomial.X + 1) ^ 4 := by
  let e : (Σ _ : Fin 2, Fin 2) ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := fun | ⟨0, a⟩ => .inr a | ⟨1, a⟩ => .inl a
      invFun := fun | .inl a => ⟨1, a⟩ | .inr a => ⟨0, a⟩
      left_inv := fun ⟨i, _⟩ ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by rcases x with _ | _ <;> rfl }
  have hre : Matrix.reindex e e (hmJoinTildeRat ex3H (fun i ↦ (ex3G i).adjMatrix ℚ)
      (fun i ↦ indexingMatrix (ex3I i) ℚ)) =
      Matrix.fromBlocks 1 (-ex3_gamma1) (-ex3_gamma0) 1 := by
    ext (a | a) (b | b)
    · simp [e, hmJoinTildeRat_apply, Matrix.one_apply]
    · simpa [e, hmJoinTildeRat_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]
        using congrFun (congrFun ex3_ratMainFuncDiag1 a) b
    · simpa [e, hmJoinTildeRat_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]
        using congrFun (congrFun ex3_ratMainFuncDiag0 a) b
    · simp [e, hmJoinTildeRat_apply, Matrix.one_apply]
  let P₃ : Matrix (Fin 2) (Fin 2) ℚ[X] := (ex3d0 * ex3d1) • 1 - ex3N0 * ex3N1
  have hP3_map : qRat (ex3d0 * ex3d1) • (1 - ex3_gamma0 * ex3_gamma1) = P₃.map qRat := by
    rw [ex3_gamma0_eq, ex3_gamma1_eq, smul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      qRat_cancel2 (qRat_ne_zero (d := ex3d0) 0 (by norm_num [ex3d0])), smul_smul, map_mul,
      mul_inv_cancel₀ (qRat_ne_zero (d := ex3d1) 0 (by norm_num [ex3d1])), one_smul]
    simp only [P₃, map_sub_rh qRat, map_smul_rh qRat, map_one_rh qRat, map_mul_rh qRat, map_mul]
  have hP3_det : P₃.det = ex3d0 * ex3d1 * ((Polynomial.X - 1) * (Polynomial.X + 1) *
      (Polynomial.X + 2) * (Polynomial.X - 5)) := by
    rw [Matrix.det_fin_two]; simp [P₃, ex3d0, ex3d1, ex3N0, ex3N1, Matrix.mul_apply]; ring
  have hdetTilde : (qRat (ex3d0 * ex3d1)) ^ 2 * (hmJoinTildeRat ex3H
      (fun i ↦ (ex3G i).adjMatrix ℚ) (fun i ↦ indexingMatrix (ex3I i) ℚ)).det = qRat P₃.det := by
    rw [← Matrix.det_reindex_self e, hre]
    exact det_fromBlocks_smul_poly (-ex3_gamma1) (-ex3_gamma0)
      (neg_mul_neg ex3_gamma0 ex3_gamma1) (ex3d0 * ex3d1) P₃ hP3_map
  refine charpoly_hmJoin_rat_of_tilde (d := ex3d0 * ex3d1) ex3H ex3G ex3I 0
    (by norm_num [ex3d0, ex3d1]) hdetTilde ?_
  rw [Fin.prod_univ_two, ex3_phi0_gen, ex3_phi1_gen, hP3_det]; dsimp only [ex3d0, ex3d1]; ring
/-- Characteristic polynomial of the $(P_2)_2$-join in Example 3 (`main.tex` L924–931). -/
theorem ex3_charpoly :
    ((hmJoin ex3H ex3G ex3I).adjMatrix ℝ).charpoly =
      (Polynomial.X + 2) * (Polynomial.X - 5) * (Polynomial.X - 1) * (Polynomial.X + 1) ^ 4 := by
  rw [charpoly_real_of_rat (hmJoin ex3H ex3G ex3I) ex3_charpoly_rat]; simp
/-- `1` is an $E_1$-main eigenvalue of $G_1 = K_2$ (`main.tex` L941). -/
theorem ex3_one_isEMain :
    IsEMainEigenvalue ((ex3G 0).adjMatrix ℝ) (indexingMatrix (ex3I 0) ℝ) 1 := by
  rw [isEMainEigenvalue_iff_transpose, ex3G_adj0]
  refine ⟨![1, 1], ?_, ne_zero_of_apply 0
    (by simp [Matrix.mulVec, dotProduct, ex3I, indexingMatrix_apply])⟩
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- `-1` is an $E_1$-non-main eigenvalue of $G_1 = K_2$ (`main.tex` L941). -/
theorem ex3_neg_one_isENonMain :
    IsENonMainEigenvalue ((ex3G 0).adjMatrix ℝ) (indexingMatrix (ex3I 0) ℝ) (-1) := by
  rw [isENonMainEigenvalue_iff, ex3G_adj0]
  refine ⟨⟨![1, -1], ne_zero_of_apply 0 (by norm_num), ?_⟩, ?_⟩
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro x hx; have h0 := congrFun hx 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, SimpleGraph.adjMatrix_top,
      Matrix.of_apply, ↓reduceIte, zero_mul, zero_add, Pi.smul_apply, smul_eq_mul] at h0
    ext t; fin_cases t
    · simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_trivial,
        Fin.sum_univ_two, indexingMatrix_apply, ex3I, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply]; norm_num at h0 ⊢; linarith
    · simp [ex3I, Matrix.mulVec, dotProduct, Fin.sum_univ_two, indexingMatrix_apply]
/-- `4` is an $E_2$-main eigenvalue of $G_2 = K_5$ (`main.tex` L953). -/
theorem ex3_four_isEMain_G1 :
    IsEMainEigenvalue ((ex3G 1).adjMatrix ℝ) (indexingMatrix (ex3I 1) ℝ) 4 := by
  rw [isEMainEigenvalue_iff_transpose, ex3G_adj1]
  refine ⟨fun _ : ex3V 1 ↦ (1 : ℝ), ?_, ne_zero_of_apply 0 (by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]; simp [ex3I, indexingMatrix_apply]; norm_num)⟩
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> norm_num
/-- `-1` is an $E_2$-main eigenvalue of $G_2 = K_5$ (`main.tex` L953). -/
theorem ex3_neg_one_isEMain_G1 :
    IsEMainEigenvalue ((ex3G 1).adjMatrix ℝ) (indexingMatrix (ex3I 1) ℝ) (-1) := by
  rw [isEMainEigenvalue_iff_transpose, ex3G_adj1]
  refine ⟨![0, 0, 1, -1, 0], ?_, ne_zero_of_apply 0
    (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, ex3I, indexingMatrix_apply])⟩
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
/-- Carried multiplicity of `-1` in Example 3 (`main.tex` L955): lower bound `3` and true `4`. -/
theorem ex3_neg_one_carried_multiplicity :
    3 ≤ (hmJoin ex3H ex3G ex3I).eigenvalueMultiplicity (-1) ∧
      (hmJoin ex3H ex3G ex3I).eigenvalueMultiplicity (-1) = 4 := by
  have hge := hmJoin_eigenvalueMultiplicity_sum_ge ex3H ex3G ex3I (-1)
  have hnot0 : ¬ IsEMainEigenvalue ((ex3G 0).adjMatrix ℝ) (indexingMatrix (ex3I 0) ℝ) (-1) :=
    (isENonMainEigenvalue_def ((ex3G 0).adjMatrix ℝ) (indexingMatrix (ex3I 0) ℝ) (-1) ▸
      ex3_neg_one_isENonMain).2
  have hc0 := count_roots_adj_real (ex3G 0) (-1) 1 (Polynomial.X - 1)
    (by rw [ex3_phi0]; simp; ring) (by norm_num)
  have hc1 := count_roots_adj_real (ex3G 1) (-1) 4 (Polynomial.X - 4)
    (by rw [ex3_phi1]; simp; ring) (by norm_num)
  rw [Fin.sum_univ_two, carriedMultiplicity_of_not_isEMain hnot0,
    carriedMultiplicity_of_isEMain ex3_neg_one_isEMain_G1, hc0, hc1, Fintype.card_fin] at hge
  refine ⟨by omega, ?_⟩
  rw [SimpleGraph.eigenvalueMultiplicity_def, SimpleGraph.spectrumMultiset_def]
  exact count_roots_adj_real (hmJoin ex3H ex3G ex3I) (-1) 4
    ((Polynomial.X + 2) * (Polynomial.X - 5) * (Polynomial.X - 1))
    (by rw [ex3_charpoly]; simp; ring) (by norm_num)

end Example3

/-! ### 4. Example 4 (`main.tex` L959–1094) -/

section Example4

/-- Base graph $H = P_3$ for Example 4 (`main.tex` L960). -/
abbrev ex4H : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
/-- Vertex type family `{Fin 2, Fin 3, Fin 4}` for $K_2$, $P_3$, and $K_{1,3}$ in Example 4. -/
abbrev ex4V : Fin 3 → Type | 0 => Fin 2 | 1 => Fin 3 | 2 => Fin 4
/-- `Fintype` instance for `ex4V i`. -/
instance instFintypeEx4V : ∀ i : Fin 3, Fintype (ex4V i)
  | 0 => inferInstance | 1 => inferInstance | 2 => inferInstance
/-- `DecidableEq` instance for `ex4V i`. -/
instance instDecidableEqEx4V : ∀ i : Fin 3, DecidableEq (ex4V i)
  | 0 => inferInstance | 1 => inferInstance | 2 => inferInstance
/-- Component graphs $G_0 = K_2$, $G_1 = P_3$, $G_2 = K_{1,3}$ for Example 4 (`L960`). -/
def ex4G : ∀ i : Fin 3, SimpleGraph (ex4V i)
  | 0 => SimpleGraph.completeGraph (Fin 2) | 1 => SimpleGraph.pathGraph 3
  | 2 => SimpleGraph.starGraph (0 : Fin 4)
/-- Decidability of adjacency in `ex4G i`. -/
instance instDecidableRelEx4GAdj : ∀ i : Fin 3, DecidableRel (ex4G i).Adj
  | 0 => inferInstanceAs (DecidableRel (SimpleGraph.completeGraph (Fin 2)).Adj)
  | 1 => inferInstanceAs (DecidableRel (SimpleGraph.pathGraph 3).Adj)
  | 2 => inferInstanceAs (DecidableRel (SimpleGraph.starGraph (0 : Fin 4)).Adj)
/-- Indexing maps `I_0 = ![0, 1]`, `I_1 = ![0, 1, 2]`, `I_2 = ![0, 0, 2, 2]` (`L991–1002`). -/
def ex4I : ∀ i : Fin 3, ex4V i → Fin 3 | 0 => ![0, 1] | 1 => ![0, 1, 2] | 2 => ![0, 0, 2, 2]
/-- Ordered vertex bijection `(Σ i : Fin 3, ex4V i) ≃ Fin 9` for Example 4. -/
def ex4Equiv : (Σ i : Fin 3, ex4V i) ≃ Fin 9 where
  toFun
    | ⟨0, u⟩ => ⟨u.val, by omega⟩
    | ⟨1, v⟩ => ⟨2 + v.val, by omega⟩
    | ⟨2, w⟩ => ⟨5 + w.val, by omega⟩
  invFun k := if h0 : k.val < 2 then ⟨0, ⟨k.val, h0⟩⟩
    else if h1 : k.val < 5 then ⟨1, ⟨k.val - 2, by omega⟩⟩ else ⟨2, ⟨k.val - 5, by omega⟩⟩
  left_inv x := by rcases x with ⟨i, u⟩; fin_cases i <;> fin_cases u <;> rfl
  right_inv k := by fin_cases k <;> rfl
/-- Explicit $9 \times 9$ adjacency matrix printed in Example 4 (`main.tex` L1024–1034). -/
def ex4ExpectedMatrix : Matrix (Fin 9) (Fin 9) ℤ := Matrix.of fun i ↦ match i with
  | 0 => ![0, 1, 1, 0, 0, 0, 0, 0, 0] | 1 => ![1, 0, 0, 1, 0, 0, 0, 0, 0]
  | 2 => ![1, 0, 0, 1, 0, 1, 1, 0, 0] | 3 => ![0, 1, 1, 0, 1, 0, 0, 0, 0]
  | 4 => ![0, 0, 0, 1, 0, 0, 0, 1, 1] | 5 => ![0, 0, 1, 0, 0, 0, 1, 1, 1]
  | 6 => ![0, 0, 1, 0, 0, 1, 0, 0, 0] | 7 => ![0, 0, 0, 0, 1, 1, 0, 0, 0]
  | 8 => ![0, 0, 0, 0, 1, 1, 0, 0, 0]
/-- Verification of the explicit $9 \times 9$ adjacency matrix in Example 4 (`L1024–1034`). -/
theorem ex4_adjMatrix : Matrix.reindex ex4Equiv ex4Equiv ((hmJoin ex4H ex4G ex4I).adjMatrix ℤ) =
    ex4ExpectedMatrix := by ext i j; fin_cases i <;> fin_cases j <;> decide
private lemma ex4G_adj0 (R : Type*) [Zero R] [One R] :
    (ex4G 0).adjMatrix R = (⊤ : SimpleGraph (Fin 2)).adjMatrix R :=
  adjMat_eq_of_eq R (SimpleGraph.completeGraph_eq_top (V := Fin 2))
private lemma ex4G_adj1 (R : Type*) [Zero R] [One R] :
    (ex4G 1).adjMatrix R = (SimpleGraph.pathGraph 3).adjMatrix R := adjMat_eq_of_eq R rfl
private lemma ex4G_adj2 (R : Type*) [Zero R] [One R] :
    (ex4G 2).adjMatrix R = (SimpleGraph.starGraph (0 : Fin 4)).adjMatrix R := adjMat_eq_of_eq R rfl
private lemma ex4_phi0_gen (R : Type*) [CommRing R] :
    ((ex4G 0).adjMatrix R).charpoly = Polynomial.X ^ 2 - 1 := by
  rw [ex4G_adj0, SimpleGraph.charpoly_adjMatrix_top]; norm_num; ring
private lemma ex4_phi1_gen (R : Type*) [CommRing R] :
    ((ex4G 1).adjMatrix R).charpoly = Polynomial.X ^ 3 - 2 * Polynomial.X := by
  rw [ex4G_adj1, SimpleGraph.charpoly_adjMatrix_pathGraph_add_two R 1,
    SimpleGraph.charpoly_adjMatrix_pathGraph_two R, SimpleGraph.charpoly_adjMatrix_pathGraph_one]
  ring
/-- Characteristic polynomial $\phi_1(\lambda) = \lambda^2 - 1$ of $K_2$ (`main.tex` L1021). -/
theorem ex4_phi0 : ((ex4G 0).adjMatrix ℝ).charpoly = Polynomial.X ^ 2 - 1 := ex4_phi0_gen ℝ
/-- Characteristic polynomial $\phi_2(\lambda) = \lambda^3 - 2\lambda$ of $P_3$ (`L1021`). -/
theorem ex4_phi1 : ((ex4G 1).adjMatrix ℝ).charpoly = Polynomial.X ^ 3 - 2 * Polynomial.X :=
  ex4_phi1_gen ℝ
/-- Characteristic polynomial $\phi_3(\lambda) = \lambda^2(\lambda^2 - 3)$ of $K_{1,3}$ (`L1021`).
-/
theorem ex4_phi2 : ((ex4G 2).adjMatrix ℝ).charpoly = Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 3) := by
  rw [ex4G_adj2, charpoly_starGraph_fin_four]
/-- Main function matrix $\Gamma_1$ of $(K_2, I_0)$ over `RatFunc ℚ` (`main.tex` L1035–1038). -/
noncomputable def ex4_gamma0 : Matrix (Fin 3) (Fin 3) (RatFunc ℚ) :=
  let x : RatFunc ℚ := (RatFunc.X : RatFunc ℚ)
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 1, 1 => x / (x ^ 2 - 1) | 0, 1 | 1, 0 => 1 / (x ^ 2 - 1) | _, _ => 0
/-- Main function matrix $\Gamma_2$ of $(P_3, I_1)$ over `RatFunc ℚ` (`main.tex` L1039–1043). -/
noncomputable def ex4_gamma1 : Matrix (Fin 3) (Fin 3) (RatFunc ℚ) :=
  let x : RatFunc ℚ := (RatFunc.X : RatFunc ℚ); let d : RatFunc ℚ := x ^ 3 - 2 * x
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 2, 2 => (x ^ 2 - 1) / d | 1, 1 => x ^ 2 / d
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 => x / d | 0, 2 | 2, 0 => 1 / d
/-- Main function matrix $\Gamma_3$ of $(K_{1,3}, I_2)$ over `RatFunc ℚ` (`L1044–1048`). -/
noncomputable def ex4_gamma2 : Matrix (Fin 3) (Fin 3) (RatFunc ℚ) :=
  let x : RatFunc ℚ := (RatFunc.X : RatFunc ℚ); let d : RatFunc ℚ := x * (x ^ 2 - 3)
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (2 * x ^ 2 + 2 * x - 2) / d | 0, 2 | 2, 0 => (2 * x + 2) / d
    | 2, 2 => (2 * x ^ 2 - 2) / d | _, _ => 0
private noncomputable def ex4d0 : ℚ[X] := Polynomial.X ^ 2 - 1
private noncomputable def ex4d1 : ℚ[X] := Polynomial.X ^ 3 - 2 * Polynomial.X
private noncomputable def ex4d2 : ℚ[X] := Polynomial.X * (Polynomial.X ^ 2 - 3)
private noncomputable def ex4N0 : Matrix (Fin 3) (Fin 3) ℚ[X] := Matrix.of fun i j ↦ match i, j with
  | 0, 0 | 1, 1 => Polynomial.X | 0, 1 | 1, 0 => 1 | _, _ => 0
private noncomputable def ex4N1 : Matrix (Fin 3) (Fin 3) ℚ[X] := Matrix.of fun i j ↦ match i, j with
  | 0, 0 | 2, 2 => Polynomial.X ^ 2 - 1 | 1, 1 => Polynomial.X ^ 2
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 => Polynomial.X | 0, 2 | 2, 0 => 1
private noncomputable def ex4N2 : Matrix (Fin 3) (Fin 3) ℚ[X] := Matrix.of fun i j ↦ match i, j with
  | 0, 0 => 2 * Polynomial.X ^ 2 + 2 * Polynomial.X - 2 | 0, 2 | 2, 0 => 2 * Polynomial.X + 2
  | 2, 2 => 2 * Polynomial.X ^ 2 - 2 | _, _ => 0
private lemma ex4_gamma0_eq : ex4_gamma0 = (qRat ex4d0)⁻¹ • ex4N0.map qRat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex4_gamma0, ex4d0, ex4N0, div_eq_mul_inv, RatFunc.algebraMap_X] <;> ring
private lemma ex4_gamma1_eq : ex4_gamma1 = (qRat ex4d1)⁻¹ • ex4N1.map qRat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex4_gamma1, ex4d1, ex4N1, div_eq_mul_inv, RatFunc.algebraMap_X, map_ofNat] <;> ring
private lemma ex4_gamma2_eq : ex4_gamma2 = (qRat ex4d2)⁻¹ • ex4N2.map qRat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex4_gamma2, ex4d2, ex4N2, div_eq_mul_inv, RatFunc.algebraMap_X, map_ofNat] <;> ring
/-- Verification of `ratMainFuncDiag` for $(K_2, I_0)$ (`ex4_gamma0`). -/
theorem ex4_ratMainFuncDiag0 :
    ratMainFuncDiag ((ex4G 0).adjMatrix ℚ) (indexingMatrix (ex4I 0) ℚ) = ex4_gamma0 := by
  let W₀ : Matrix (Fin 2) (Fin 3) ℚ[X] := Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 1, 1 => Polynomial.X | 0, 1 | 1, 0 => 1 | _, _ => 0
  rw [ex4_gamma0_eq, ex4G_adj0]
  refine ratMainFuncDiag_eq_of_poly 2 (by norm_num [ex4d0]) (W₀ := W₀) ?_ ?_ <;>
    (refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [W₀, ex4d0, ex4N0,
      ex4I, Matrix.mul_apply, Matrix.charmatrix_apply, indexingMatrix_apply] <;> ring)
/-- Verification of `ratMainFuncDiag` for $(P_3, I_1)$ (`ex4_gamma1`). -/
theorem ex4_ratMainFuncDiag1 :
    ratMainFuncDiag ((ex4G 1).adjMatrix ℚ) (indexingMatrix (ex4I 1) ℚ) = ex4_gamma1 := by
  rw [ex4_gamma1_eq, ex4G_adj1]
  refine ratMainFuncDiag_eq_of_poly 2 (by norm_num [ex4d1]) (W₀ := ex4N1) ?_ ?_ <;>
    (refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [ex4N1, ex4d1, ex4I,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.charmatrix_apply, SimpleGraph.adjMatrix_apply,
      SimpleGraph.pathGraph_adj, indexingMatrix_apply] <;> ring)
/-- Verification of `ratMainFuncDiag` for $(K_{1,3}, I_2)$ (`ex4_gamma2`). -/
theorem ex4_ratMainFuncDiag2 :
    ratMainFuncDiag ((ex4G 2).adjMatrix ℚ) (indexingMatrix (ex4I 2) ℚ) = ex4_gamma2 := by
  let W₀ : Matrix (Fin 4) (Fin 3) ℚ[X] := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Polynomial.X * (Polynomial.X + 1) | 1, 0 => Polynomial.X ^ 2 + Polynomial.X - 2
    | 2, 0 | 3, 0 => Polynomial.X + 1 | 0, 2 => 2 * Polynomial.X | 1, 2 => 2
    | 2, 2 | 3, 2 => Polynomial.X ^ 2 - 1 | _, _ => 0
  rw [ex4_gamma2_eq, ex4G_adj2]
  refine ratMainFuncDiag_eq_of_poly 2 (by norm_num [ex4d2]) (W₀ := W₀) ?_ ?_ <;>
    (refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [W₀, ex4d2, ex4N2,
      ex4I, Matrix.mul_apply, Fin.sum_univ_four, Matrix.charmatrix_apply,
      SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj, indexingMatrix_apply] <;> ring)
private lemma ex4_charpoly_rat : ((hmJoin ex4H ex4G ex4I).adjMatrix ℚ).charpoly =
    Polynomial.X * (Polynomial.X ^ 8 - 12 * Polynomial.X ^ 6 - 2 * Polynomial.X ^ 5 +
      39 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 3 - 34 * Polynomial.X ^ 2 -
      10 * Polynomial.X + 2) := by
  let e : (Σ _ : Fin 3, Fin 3) ≃ (Fin 2 × Fin 3) ⊕ Fin 3 :=
    { toFun := fun | ⟨0, c⟩ => .inl (0, c) | ⟨1, c⟩ => .inr c | ⟨2, c⟩ => .inl (1, c)
      invFun := fun | .inl (0, c) => ⟨0, c⟩ | .inl (1, c) => ⟨2, c⟩ | .inr c => ⟨1, c⟩
      left_inv := fun ⟨i, _⟩ ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨i, _⟩ | _ <;> [fin_cases i; skip] <;> rfl }
  let B : Matrix (Fin 2 × Fin 3) (Fin 3) (RatFunc ℚ) :=
    Matrix.of fun p b ↦ match p.1 with | 0 => -ex4_gamma0 p.2 b | 1 => -ex4_gamma2 p.2 b
  let C : Matrix (Fin 3) (Fin 2 × Fin 3) (RatFunc ℚ) := Matrix.of fun a p ↦ -ex4_gamma1 a p.2
  have hre : Matrix.reindex e e (hmJoinTildeRat ex4H (fun i ↦ (ex4G i).adjMatrix ℚ)
      (fun i ↦ indexingMatrix (ex4I i) ℚ)) = Matrix.fromBlocks 1 B C 1 := by
    ext (⟨i, a⟩ | a) (⟨j, b⟩ | b)
    · fin_cases i <;> fin_cases j <;> simp [e, hmJoinTildeRat_apply, Matrix.one_apply,
        SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]
    · fin_cases i
      · simpa [e, B, hmJoinTildeRat_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]
          using congrFun (congrFun ex4_ratMainFuncDiag0 a) b
      · simpa [e, B, hmJoinTildeRat_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]
          using congrFun (congrFun ex4_ratMainFuncDiag2 a) b
    · fin_cases j <;>
        simpa [e, C, hmJoinTildeRat_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]
          using congrFun (congrFun ex4_ratMainFuncDiag1 a) b
    · simp [e, hmJoinTildeRat_apply, Matrix.one_apply]
  have hCB : C * B = ex4_gamma1 * (ex4_gamma0 + ex4_gamma2) := by
    ext a b; simp [C, B, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_three, mul_add]; ring
  let P₄ : Matrix (Fin 3) (Fin 3) ℚ[X] :=
    (ex4d0 * ex4d1 * ex4d2) • 1 - ex4N1 * (ex4d2 • ex4N0 + ex4d0 • ex4N2)
  have hP4_map : qRat (ex4d0 * ex4d1 * ex4d2) • (1 - ex4_gamma1 * (ex4_gamma0 + ex4_gamma2)) =
      P₄.map qRat := by
    rw [ex4_gamma0_eq, ex4_gamma1_eq, ex4_gamma2_eq, smul_sub, Matrix.smul_mul, smul_smul,
      qRat_cancel3 (qRat_ne_zero (d := ex4d1) 2 (by norm_num [ex4d1])), ← Matrix.mul_smul,
      smul_add, smul_smul, smul_smul,
      qRat_cancel2 (qRat_ne_zero (d := ex4d0) 2 (by norm_num [ex4d0])),
      qRat_cancel2_r (qRat_ne_zero (d := ex4d2) 2 (by norm_num [ex4d2]))]
    simp only [P₄, map_sub_rh qRat, map_add_rh qRat, map_smul_rh qRat, map_one_rh qRat,
      map_mul_rh qRat, map_mul]
  have hP4_det : P₄.det = (ex4d0 * ex4d1 * ex4d2) ^ 2 *
      (Polynomial.X ^ 8 - 12 * Polynomial.X ^ 6 - 2 * Polynomial.X ^ 5 + 39 * Polynomial.X ^ 4 +
        6 * Polynomial.X ^ 3 - 34 * Polynomial.X ^ 2 - 10 * Polynomial.X + 2) := by
    rw [Matrix.det_fin_three]; simp [P₄, ex4d0, ex4d1, ex4d2, ex4N0, ex4N1, ex4N2, Matrix.mul_apply,
      Fin.sum_univ_three]; ring
  have hdetTilde : (qRat (ex4d0 * ex4d1 * ex4d2)) ^ 3 * (hmJoinTildeRat ex4H
      (fun i ↦ (ex4G i).adjMatrix ℚ) (fun i ↦ indexingMatrix (ex4I i) ℚ)).det = qRat P₄.det := by
    rw [← Matrix.det_reindex_self e, hre]
    exact det_fromBlocks_smul_poly B C hCB (ex4d0 * ex4d1 * ex4d2) P₄ hP4_map
  refine charpoly_hmJoin_rat_of_tilde (d := ex4d0 * ex4d1 * ex4d2) ex4H ex4G ex4I 2
    (by norm_num [ex4d0, ex4d1, ex4d2]) hdetTilde ?_
  rw [Fin.prod_univ_three, ex4_phi0_gen, ex4_phi1_gen, ex4G_adj2, charpoly_starGraph_fin_four,
    hP4_det]; dsimp only [ex4d0, ex4d1, ex4d2]; ring
/-- Characteristic polynomial of the $(P_3)_3$-join in Example 4 (`main.tex` L1049–1057). -/
theorem ex4_charpoly :
    ((hmJoin ex4H ex4G ex4I).adjMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X ^ 8 - 12 * Polynomial.X ^ 6 - 2 * Polynomial.X ^ 5 +
        39 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 3 - 34 * Polynomial.X ^ 2 -
        10 * Polynomial.X + 2) := by
  rw [charpoly_real_of_rat (hmJoin ex4H ex4G ex4I) ex4_charpoly_rat]; simp
/-- Every eigenvalue of $G_1 = K_2$ and $G_2 = P_3$ is $E_i$-main (`main.tex` L1090). -/
theorem ex4_all_G0_G1_main :
    (∀ μ : ℝ, ¬ IsENonMainEigenvalue ((ex4G 0).adjMatrix ℝ) (indexingMatrix (ex4I 0) ℝ) μ) ∧
      (∀ μ : ℝ, ¬ IsENonMainEigenvalue ((ex4G 1).adjMatrix ℝ) (indexingMatrix (ex4I 1) ℝ) μ) := by
  constructor <;> intro μ <;> refine not_isENonMainEigenvalue_of_basis_cols (fun v ↦ ?_) μ
  · exact ⟨v.castSucc, fun u ↦ by fin_cases v <;> fin_cases u <;> simp [ex4I, indexingMatrix_apply]⟩
  · exact ⟨v, fun u ↦ by fin_cases v <;> fin_cases u <;> simp [ex4I, indexingMatrix_apply]⟩
/-- All eigenvalues $\{0, \sqrt{3}, -\sqrt{3}\}$ of $G_3 = K_{1,3}$ are $E_3$-main (`L1091`). -/
theorem ex4_all_G2_main : ∀ μ : ℝ, μ ∈ (ex4G 2).spectrumMultiset →
    IsEMainEigenvalue ((ex4G 2).adjMatrix ℝ) (indexingMatrix (ex4I 2) ℝ) μ := by
  intro μ hμ
  rw [SimpleGraph.mem_spectrumMultiset_iff_eval_charpoly_eq_zero, ex4_phi2] at hμ
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_ofNat, mul_eq_zero] at hμ
  rw [isEMainEigenvalue_iff_transpose, ex4G_adj2]
  rcases hμ with h0 | h3
  · obtain rfl : μ = 0 := eq_zero_of_pow_eq_zero h0
    refine ⟨![0, -1, 1, 0], ?_,
      ne_zero_of_apply 0 (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, ex4I])⟩
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, SimpleGraph.starGraph_adj]
  · have hsq : μ ^ 2 = 3 := sub_eq_zero.mp h3
    refine ⟨![μ, 1, 1, 1], ?_,
      ne_zero_of_apply 2 (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, ex4I])⟩
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, SimpleGraph.starGraph_adj]
    linarith [show μ * μ = 3 by linear_combination hsq]
/-- `0` belongs to the adjacency spectrum of the $(P_3)_3$-join in Example 4 (`L1092`). -/
theorem ex4_zero_mem_spectrum : (0 : ℝ) ∈ (hmJoin ex4H ex4G ex4I).spectrumMultiset := by
  rw [SimpleGraph.mem_spectrumMultiset_iff_eval_charpoly_eq_zero, ex4_charpoly]; simp
/-- Carried multiplicity values `-2` and `-1` for eigenvalue `0` of $G_2$ and $G_3$ (`L1092`). -/
theorem ex4_zero_carried_multiplicity :
    carriedMultiplicity ((ex4G 1).adjMatrix ℝ) (indexingMatrix (ex4I 1) ℝ) 0 = -2 ∧
      carriedMultiplicity ((ex4G 2).adjMatrix ℝ) (indexingMatrix (ex4I 2) ℝ) 0 = -1 := by
  have hm1 : IsEMainEigenvalue ((ex4G 1).adjMatrix ℝ) (indexingMatrix (ex4I 1) ℝ) 0 := by
    obtain ⟨v, hne, hv⟩ := (SimpleGraph.mem_spectrumMultiset_iff_exists_eigenvector (ex4G 1) 0).mp
      (by rw [SimpleGraph.mem_spectrumMultiset_iff_eval_charpoly_eq_zero, ex4_phi1]; simp)
    by_contra hnot
    exact ex4_all_G0_G1_main.2 0 ((isENonMainEigenvalue_def _ _ _).mpr
      ⟨⟨v, hne, (SimpleGraph.mem_eigenspace_iff _ _ _).mp hv⟩, hnot⟩)
  have hm2 : IsEMainEigenvalue ((ex4G 2).adjMatrix ℝ) (indexingMatrix (ex4I 2) ℝ) 0 :=
    ex4_all_G2_main 0
      (by rw [SimpleGraph.mem_spectrumMultiset_iff_eval_charpoly_eq_zero, ex4_phi2]; simp)
  have hc1 := count_roots_adj_real (ex4G 1) 0 1 (Polynomial.X ^ 2 - 2)
    (by rw [ex4_phi1]; simp; ring) (by norm_num)
  have hc2 := count_roots_adj_real (ex4G 2) 0 2 (Polynomial.X ^ 2 - 3)
    (by rw [ex4_phi2]; simp) (by norm_num)
  rw [carriedMultiplicity_of_isEMain hm1, carriedMultiplicity_of_isEMain hm2, hc1, hc2,
    Fintype.card_fin]; norm_num

end Example4

/-! ### 5. Example 5 and `fig:figure-4` (`main.tex` L1239–1311) -/

section Example5

/-- Distinguishing subsets $S_0 = \{0\}$, $S_1 = \{2, 3\}$, $S_2 = \{0, 2, 4\}$,
$S_3 = \{\mathrm{inl}\,2, \mathrm{inr}\,2\}$ from `fig:figure-4` (`main.tex` L1250–1294). -/
def ex5S : ∀ i : Fin 4, Set (ex1V i)
  | 0 => {0} | 1 => {2, 3} | 2 => {0, 2, 4} | 3 => {Sum.inl 2, Sum.inr 2}
/-- Explicit $H_5$-join indexing maps for `fig:figure-4` (`main.tex` L1250–1294). -/
def ex5Index : ∀ i : Fin 4, ex1V i → Fin 5
  | 0 => ![0, 1, 1] | 1 => ![2, 2, 0, 0] | 2 => ![0, 3, 0, 3, 0]
  | 3 => Sum.elim ![4, 4, 0] ![4, 4, 0]
private lemma ex5_genJoinIndexingMap_eq : ∀ [∀ i, DecidablePred (· ∈ ex5S i)],
    genJoinIndexingMap (Equiv.refl (Fin 4)) ex5S = ex5Index := by
  intro _; funext i v; fin_cases i
  · fin_cases v <;> simp [genJoinIndexingMap_def, ex5S, ex5Index]
  · fin_cases v <;> simp [genJoinIndexingMap_def, ex5S, ex5Index]
  · fin_cases v <;> simp [genJoinIndexingMap_def, ex5S, ex5Index]
  · rcases v with v | v <;> fin_cases v <;> simp [genJoinIndexingMap_def, ex5S, ex5Index]
/-- Example 5 (`fig:figure-4`, `main.tex` L1239–1307): the $(P_4)$-generalized join equals the
$(P_4)_5$-join for both the prose $P_4$ family and the TikZ $K_{1,3}$ variant. -/
theorem ex5_hGenJoin_eq_hmJoin :
    hGenJoin ex1BaseP4 ex1GraphsP4 ex5S = hmJoin ex1BaseP4 ex1GraphsP4 ex5Index ∧
      hGenJoin ex1BaseP4 ex1GraphsTikZ ex5S = hmJoin ex1BaseP4 ex1GraphsTikZ ex5Index := by
  classical
  exact ⟨by rw [hGenJoin_eq_hmJoin (Equiv.refl (Fin 4)) ex1BaseP4 ex1GraphsP4 ex5S,
      ex5_genJoinIndexingMap_eq],
    by rw [hGenJoin_eq_hmJoin (Equiv.refl (Fin 4)) ex1BaseP4 ex1GraphsTikZ ex5S,
      ex5_genJoinIndexingMap_eq]⟩
/-- Inter-block blue edges in `fig:figure-4` (`main.tex` L1267–1286, L1300–1302). -/
theorem ex5_cross_edges (G : ∀ i : Fin 4, SimpleGraph (ex1V i)) :
    (∀ (u : ex1V 0) (v : ex1V 1),
      (hGenJoin ex1BaseP4 G ex5S).Adj ⟨0, u⟩ ⟨1, v⟩ ↔ u = 0 ∧ (v = 2 ∨ v = 3)) ∧
    (∀ (u : ex1V 1) (v : ex1V 2),
      (hGenJoin ex1BaseP4 G ex5S).Adj ⟨1, u⟩ ⟨2, v⟩ ↔
        (u = 2 ∨ u = 3) ∧ (v = 0 ∨ v = 2 ∨ v = 4)) ∧
    (∀ (u : ex1V 2) (v : ex1V 3),
      (hGenJoin ex1BaseP4 G ex5S).Adj ⟨2, u⟩ ⟨3, v⟩ ↔
        (u = 0 ∨ u = 2 ∨ u = 4) ∧ (v = .inl 2 ∨ v = .inr 2)) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro u v <;> rw [hGenJoin_adj_mk_of_ne (by decide)]
  · have hH : ex1BaseP4.Adj 0 1 := by simp [ex1BaseP4_def, SimpleGraph.pathGraph_adj]
    simp [hH, ex5S]
  · have hH : ex1BaseP4.Adj 1 2 := by simp [ex1BaseP4_def, SimpleGraph.pathGraph_adj]
    simp [hH, ex5S]
  · have hH : ex1BaseP4.Adj 2 3 := by simp [ex1BaseP4_def, SimpleGraph.pathGraph_adj]
    simp [hH, ex5S]

end Example5

end Papers.arxiv_2402_10557
