module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Calderini, Alessio Caminata, Irene
   Villa, "A new multivariate primitive from CCZ equivalence", arXiv:2405.20968,
   https://arxiv.org/abs/2405.20968. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20968.ANF

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# The $t$-Twisting Construction and Generic Multivariate CCZ Scheme

This module formalizes Section 2 and Section 3.1–3.2.1 of Calderini, Caminata, and Villa,
*A new multivariate primitive from CCZ equivalence* (`arXiv:2405.20968`):

- Coordinate splitting equivalences `splitVecEquiv` and `splitPairEquiv`.
- Definition 2: the $(n+m) \times (n+m)$ involutive matrix $M_t$, proof
  that $M_t = M_t^T = M_t^{-1}$, symmetry of $t$-twist equivalence, equivalence-relation property
  of its reflexive closure, and counterexamples showing raw $t$-twist is not reflexive/transitive
  for $t \ge 1$.
- Theorem 1: graph characterization
  $M_t(\mathcal{G}_F) = \mathcal{G}_G$ and algebraic degree bound for $U(T_y^{-1}(x), y)$ (both
  the sharp $\max(d, 1) \cdot d'$ bound for all $0 \le t \le \min(n, m)$ and the literal
  $d \cdot d'$ bound for $1 \le t$, plus the $t = 0$ counterexample).
- Section 2.2.1–2.2.2: twisting of quadratic functions with affine $T$ (EA equivalence via
  $G = F \circ A + B$, plus counterexample to $G = F \circ A$) and quadratic $T(x, y) = \ell(x) +
  \mathfrak{q}(y)$ (degree $\le 4$).
- Section 3.1: the generic CCZ encryption and signature scheme, exact decryption preimage
  characterization, signature verification correctness, and surjectivity condition.
- Section 3.2.1 Remark: reduction without loss of generality to $\ell(x) = x$.
-/

public section

namespace Papers.arxiv_2405_20968

section Splitting

variable (K : Type*) [Semiring K]

/-- Linear equivalence splitting `Fin n → K` into `(Fin t → K) × (Fin (n - t) → K)` when `t ≤ n`. -/
def splitVecEquiv {t n : ℕ} (ht : t ≤ n) :
    (Fin n → K) ≃ₗ[K] (Fin t → K) × (Fin (n - t) → K) where
  toFun v := (fun i ↦ v ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩, fun j ↦ v ⟨t + j.1, by omega⟩)
  invFun p k := if h : k.1 < t then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - t, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    ext k
    dsimp only
    split_ifs with h
    · rfl
    · congr 1
      ext
      dsimp only
      omega
  right_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp [i.2]
    · have hnot : ¬ (t + i.1 < t) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))

theorem splitVecEquiv_apply_fst {t n : ℕ} (ht : t ≤ n) (v : Fin n → K) (i : Fin t) :
    (splitVecEquiv K ht v).1 i = v ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩ := by
  rfl

theorem splitVecEquiv_apply_snd {t n : ℕ} (ht : t ≤ n) (v : Fin n → K) (j : Fin (n - t)) :
    (splitVecEquiv K ht v).2 j = v ⟨t + j.1, by omega⟩ := by
  rfl

theorem splitVecEquiv_symm_apply_lt {t n : ℕ} (ht : t ≤ n)
    (p : (Fin t → K) × (Fin (n - t) → K)) (k : Fin n) (hk : k.1 < t) :
    (splitVecEquiv K ht).symm p k = p.1 ⟨k.1, hk⟩ := by
  simp [splitVecEquiv, hk]

theorem splitVecEquiv_symm_apply_ge {t n : ℕ} (ht : t ≤ n)
    (p : (Fin t → K) × (Fin (n - t) → K)) (k : Fin n) (hk : ¬ k.1 < t) :
    (splitVecEquiv K ht).symm p k = p.2 ⟨k.1 - t, by omega⟩ := by
  simp [splitVecEquiv, hk]

/-- Linear equivalence splitting `Fin (n + m) → K` into `(Fin n → K) × (Fin m → K)`. -/
def splitPairEquiv (n m : ℕ) :
    (Fin (n + m) → K) ≃ₗ[K] (Fin n → K) × (Fin m → K) where
  toFun v := (fun i ↦ v ⟨i.1, by omega⟩, fun j ↦ v ⟨n + j.1, by omega⟩)
  invFun p k := if h : k.1 < n then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - n, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    ext k
    dsimp only
    split_ifs with h
    · rfl
    · congr 1
      ext
      dsimp only
      omega
  right_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp [i.2]
    · have hnot : ¬ (n + i.1 < n) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))

end Splitting

section CombineMap

/-- Combine two block functions `T : K^t × K^{n-t} → K^t` and `U : K^t × K^{n-t} → K^{m-t}` into a
single map `F : K^n → K^m` as in Equation `(1)`. -/
def combineMap {K : Type*} [Semiring K] {n m t : ℕ} (htn : t ≤ n) (htm : t ≤ m)
    (T : (Fin t → K) → (Fin (n - t) → K) → (Fin t → K))
    (U : (Fin t → K) → (Fin (n - t) → K) → (Fin (m - t) → K)) :
    (Fin n → K) → (Fin m → K) :=
  fun z ↦
    let p := splitVecEquiv K htn z
    (splitVecEquiv K htm).symm (T p.1 p.2, U p.1 p.2)

theorem combineMap_apply {K : Type*} [Semiring K] {n m t : ℕ}
    (htn : t ≤ n) (htm : t ≤ m)
    (T : (Fin t → K) → (Fin (n - t) → K) → (Fin t → K))
    (U : (Fin t → K) → (Fin (n - t) → K) → (Fin (m - t) → K))
    (z : Fin n → K) :
    combineMap htn htm T U z =
      (splitVecEquiv K htm).symm
        (T (splitVecEquiv K htn z).1 (splitVecEquiv K htn z).2,
         U (splitVecEquiv K htn z).1 (splitVecEquiv K htn z).2) := by
  rfl

theorem splitVecEquiv_combineMap {K : Type*} [Semiring K] {n m t : ℕ}
    (htn : t ≤ n) (htm : t ≤ m)
    (T : (Fin t → K) → (Fin (n - t) → K) → (Fin t → K))
    (U : (Fin t → K) → (Fin (n - t) → K) → (Fin (m - t) → K))
    (x : Fin t → K) (y : Fin (n - t) → K) :
    splitVecEquiv K htm (combineMap htn htm T U ((splitVecEquiv K htn).symm (x, y))) =
      (T x y, U x y) := by
  simp [combineMap]

end CombineMap

section TwistMatrix

/-- Underlying index involution of the $t$-twist matrix $M_t$ on `Fin (n + m)`. -/
private def twistPermFun {n m t : ℕ} (_htn : t ≤ n) (htm : t ≤ m)
    (i : Fin (n + m)) : Fin (n + m) :=
  if _h1 : i.1 < t then ⟨n + i.1, by omega⟩
  else if _h2 : i.1 < n then i
  else if _h3 : i.1 < n + t then ⟨i.1 - n, by omega⟩
  else i

private lemma twistPermFun_involutive {n m t : ℕ} (htn : t ≤ n) (htm : t ≤ m)
    (i : Fin (n + m)) :
    twistPermFun htn htm (twistPermFun htn htm i) = i := by
  unfold twistPermFun
  by_cases h1 : i.1 < t
  · have hn1 : ¬ (n + i.1 < t) := by omega
    have hn2 : ¬ (n + i.1 < n) := by omega
    have hn3 : n + i.1 < n + t := by omega
    simp only [h1, ↓reduceDIte, hn1, hn2, hn3]
    ext; dsimp only; omega
  · by_cases h2 : i.1 < n
    · simp only [h1, h2, ↓reduceDIte]
    · by_cases h3 : i.1 < n + t
      · have hk1 : i.1 - n < t := by omega
        simp only [h1, h2, h3, ↓reduceDIte, hk1]
        ext; dsimp only; omega
      · simp only [h1, h2, h3, ↓reduceDIte]

/-- Definition 2: The $(n+m) \times (n+m)$ block matrix $M_t$ swapping the
first $t$ input coordinates with the first $t$ output coordinates. -/
def twistMatrix (K : Type*) [CommRing K] {n m t : ℕ} (htn : t ≤ n) (htm : t ≤ m) :
    Matrix (Fin (n + m)) (Fin (n + m)) K :=
  Matrix.of fun i j ↦ if twistPermFun htn htm i = j then 1 else 0

/-- Definition 2: $M_t = M_t^T$. -/
theorem twistMatrix_transpose (K : Type*) [CommRing K] {n m t : ℕ}
    (htn : t ≤ n) (htm : t ≤ m) :
    (twistMatrix K htn htm).transpose = twistMatrix K htn htm := by
  ext i j
  simp only [Matrix.transpose_apply, twistMatrix, Matrix.of_apply]
  have hiff : twistPermFun htn htm j = i ↔ twistPermFun htn htm i = j := by
    constructor <;> (intro h; rw [← h, twistPermFun_involutive])
  simp [hiff]

/-- Definition 2: $M_t^2 = I_{n+m}$ (hence $M_t = M_t^{-1}$). -/
theorem twistMatrix_mul_self (K : Type*) [CommRing K] {n m t : ℕ}
    (htn : t ≤ n) (htm : t ≤ m) :
    twistMatrix K htn htm * twistMatrix K htn htm = 1 := by
  ext i j
  simp only [Matrix.mul_apply, twistMatrix, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (twistPermFun htn htm i)]
  · simp [twistPermFun_involutive]
  · intro k _ hk
    simp [Ne.symm hk]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The linear bijection on `K^n × K^m` corresponding to the $t$-twist matrix $M_t$:
`((x, y), (u, v)) ↦ ((u, y), (x, v))`. -/
def twistLinEquiv (K : Type*) [CommRing K] {n m t : ℕ} (htn : t ≤ n) (htm : t ≤ m) :
    ((Fin n → K) × (Fin m → K)) ≃ₗ[K] ((Fin n → K) × (Fin m → K)) where
  toFun p :=
    let xy := splitVecEquiv K htn p.1
    let uv := splitVecEquiv K htm p.2
    ((splitVecEquiv K htn).symm (uv.1, xy.2), (splitVecEquiv K htm).symm (xy.1, uv.2))
  invFun p :=
    let xy := splitVecEquiv K htn p.1
    let uv := splitVecEquiv K htm p.2
    ((splitVecEquiv K htn).symm (uv.1, xy.2), (splitVecEquiv K htm).symm (xy.1, uv.2))
  map_add' p q := by
    dsimp only
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    refine Prod.ext ?_ ?_
    · dsimp only; rw [← Prod.mk_add_mk, map_add]; rfl
    · dsimp only; rw [← Prod.mk_add_mk, map_add]; rfl
  map_smul' c p := by
    dsimp only
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply]
    refine Prod.ext ?_ ?_
    · dsimp only; rw [← Prod.smul_mk, map_smul]; rfl
    · dsimp only; rw [← Prod.smul_mk, map_smul]; rfl
  left_inv p := by
    refine Prod.ext ?_ ?_ <;> simp
  right_inv p := by
    refine Prod.ext ?_ ?_ <;> simp

theorem twistLinEquiv_symm (K : Type*) [CommRing K] {n m t : ℕ}
    (htn : t ≤ n) (htm : t ≤ m) :
    (twistLinEquiv K htn htm).symm = twistLinEquiv K htn htm := by
  rfl

theorem twistLinEquiv_apply_split (K : Type*) [CommRing K] {n m t : ℕ}
    (htn : t ≤ n) (htm : t ≤ m)
    (x : Fin t → K) (y : Fin (n - t) → K) (u : Fin t → K) (v : Fin (m - t) → K) :
    twistLinEquiv K htn htm
      ((splitVecEquiv K htn).symm (x, y), (splitVecEquiv K htm).symm (u, v)) =
      ((splitVecEquiv K htn).symm (u, y), (splitVecEquiv K htm).symm (x, v)) := by
  simp [twistLinEquiv]

/-- Compatibility between matrix multiplication by $M_t$ on `K^{n+m}` and `twistLinEquiv` on
`K^n × K^m` via `splitPairEquiv`. -/
theorem splitPairEquiv_twistMatrix_mulVec (K : Type*) [CommRing K] {n m t : ℕ}
    (htn : t ≤ n) (htm : t ≤ m) (z : Fin (n + m) → K) :
    splitPairEquiv K n m ((twistMatrix K htn htm).mulVec z) =
      twistLinEquiv K htn htm (splitPairEquiv K n m z) := by
  have hmul : ∀ i : Fin (n + m),
      (twistMatrix K htn htm).mulVec z i = z (twistPermFun htn htm i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, twistMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single (twistPermFun htn htm i)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · change (twistMatrix K htn htm).mulVec z ⟨i.1, by omega⟩ =
      ((splitVecEquiv K htn).symm
        ((splitVecEquiv K htm (splitPairEquiv K n m z).2).1,
         (splitVecEquiv K htn (splitPairEquiv K n m z).1).2)) i
    rw [hmul]
    by_cases hi : i.1 < t
    · rw [splitVecEquiv_symm_apply_lt K htn _ i hi]
      simp only [twistPermFun, hi, ↓reduceDIte, splitVecEquiv_apply_fst, splitPairEquiv,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    · rw [splitVecEquiv_symm_apply_ge K htn _ i hi]
      have hin : i.1 < n := i.2
      simp only [twistPermFun, hi, hin, ↓reduceDIte, splitVecEquiv_apply_snd, splitPairEquiv,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; ext; dsimp only; omega
  · change (twistMatrix K htn htm).mulVec z ⟨n + i.1, by omega⟩ =
      ((splitVecEquiv K htm).symm
        ((splitVecEquiv K htn (splitPairEquiv K n m z).1).1,
         (splitVecEquiv K htm (splitPairEquiv K n m z).2).2)) i
    rw [hmul]
    by_cases hi : i.1 < t
    · rw [splitVecEquiv_symm_apply_lt K htm _ i hi]
      have h1 : ¬ (n + i.1 < t) := by omega
      have h2 : ¬ (n + i.1 < n) := by omega
      have h3 : n + i.1 < n + t := by omega
      simp only [twistPermFun, h1, h2, h3, ↓reduceDIte, splitVecEquiv_apply_fst, splitPairEquiv,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; ext; dsimp only; omega
    · rw [splitVecEquiv_symm_apply_ge K htm _ i hi]
      have h1 : ¬ (n + i.1 < t) := by omega
      have h2 : ¬ (n + i.1 < n) := by omega
      have h3 : ¬ (n + i.1 < n + t) := by omega
      simp only [twistPermFun, h1, h2, h3, ↓reduceDIte, splitVecEquiv_apply_snd, splitPairEquiv,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; ext; dsimp only; omega

/-- Definition 2: `F` and `G` are equivalent via $t$-twist if
$\mathcal{G}_G = M_t(\mathcal{G}_F)$. -/
def IsTwistEquiv {K : Type*} [Field K] {n m t : ℕ} (htn : t ≤ n) (htm : t ≤ m)
    (F G : (Fin n → K) → (Fin m → K)) : Prop :=
  (twistLinEquiv K htn htm) '' graph F = graph G

theorem isTwistEquiv_iff {K : Type*} [Field K] {n m t : ℕ} (htn : t ≤ n) (htm : t ≤ m)
    (F G : (Fin n → K) → (Fin m → K)) :
    IsTwistEquiv htn htm F G ↔ (twistLinEquiv K htn htm) '' graph F = graph G := by
  rfl

theorem IsTwistEquiv.toCCZ {K : Type*} [Field K] {n m t : ℕ} {htn : t ≤ n} {htm : t ≤ m}
    {F G : (Fin n → K) → (Fin m → K)} (h : IsTwistEquiv htn htm F G) :
    IsCCZEquiv F G :=
  (isCCZEquiv_iff F G).mpr ⟨(twistLinEquiv K htn htm).toAffineEquiv, h⟩

/-- Symmetry of the $t$-twist relation (follows from $M_t^2 = I$). -/
theorem IsTwistEquiv.symm {K : Type*} [Field K] {n m t : ℕ} {htn : t ≤ n} {htm : t ≤ m}
    {F G : (Fin n → K) → (Fin m → K)} (h : IsTwistEquiv htn htm F G) :
    IsTwistEquiv htn htm G F := by
  unfold IsTwistEquiv at h ⊢
  rw [← h, Set.image_image]
  have hid : ∀ p, twistLinEquiv K htn htm (twistLinEquiv K htn htm p) = p :=
    (twistLinEquiv K htn htm).left_inv
  simp [hid]

/-- The reflexive closure `F = G ∨ IsTwistEquiv htn htm F G` is an equivalence relation on
functions `K^n → K^m`. -/
theorem isTwistOrEq_equivalence {K : Type*} [Field K] {n m t : ℕ} (htn : t ≤ n) (htm : t ≤ m) :
    Equivalence (fun F G : (Fin n → K) → (Fin m → K) ↦ F = G ∨ IsTwistEquiv htn htm F G) := by
  refine ⟨fun _ ↦ Or.inl rfl, ?_, ?_⟩
  · intro F G h
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr h.symm
  · intro F G H h1 h2
    rcases h1 with rfl | h1
    · exact h2
    · rcases h2 with rfl | h2
      · exact Or.inr h1
      · left
        have hEq : graph H = graph F := by
          rw [← h2, ← h1, Set.image_image]
          have hid : ∀ p, twistLinEquiv K htn htm (twistLinEquiv K htn htm p) = p :=
            (twistLinEquiv K htn htm).left_inv
          simp [hid]
        exact (graph_injective hEq).symm

/-- Formalization note on Definition 2: for $t \ge 1$, the raw $t$-twist
relation $\mathcal{G}_G = M_t(\mathcal{G}_F)$ is symmetric but neither reflexive nor transitive,
even on $t$-twistable maps (witnessed by $F(x) = x + 1$ over $\mathbb{F}_3$ with $n = m = t = 1$).
-/
theorem not_isTwistEquiv_refl_and_trans_counterexample :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = 3 ∧
      ∃ (F G : (Fin 1 → K) → (Fin 1 → K)),
        IsTwistEquiv (n := 1) (m := 1) (t := 1) le_rfl le_rfl F G ∧
        IsTwistEquiv (n := 1) (m := 1) (t := 1) le_rfl le_rfl G F ∧
        ¬ IsTwistEquiv (n := 1) (m := 1) (t := 1) le_rfl le_rfl F F := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨ZMod 3, inferInstance, inferInstance, by simp, ?_⟩
  let F : (Fin 1 → ZMod 3) → (Fin 1 → ZMod 3) := fun x _ ↦ x 0 + 1
  let G : (Fin 1 → ZMod 3) → (Fin 1 → ZMod 3) := fun x _ ↦ x 0 - 1
  have hFG : IsTwistEquiv (K := ZMod 3) (n := 1) (m := 1) (t := 1) le_rfl le_rfl F G := by
    ext ⟨u, v⟩
    simp only [Set.mem_image, mem_graph_iff, Prod.exists]
    constructor
    · rintro ⟨x, y, rfl, hpair⟩
      have hu : (twistLinEquiv (ZMod 3) le_rfl le_rfl (x, F x)).1 = u := congrArg Prod.fst hpair
      have hv : (twistLinEquiv (ZMod 3) le_rfl le_rfl (x, F x)).2 = v := congrArg Prod.snd hpair
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have h1 : F x 0 = u 0 := by simpa [twistLinEquiv, splitVecEquiv] using congrFun hu 0
      have h2 : x 0 = v 0 := by simpa [twistLinEquiv, splitVecEquiv] using congrFun hv 0
      have h3 : x 0 + 1 = u 0 := h1
      change v 0 = u 0 - 1
      rw [← h2, ← h3]
      ring
    · intro hv
      refine ⟨v, F v, rfl, ?_⟩
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have hv0 : v 0 = u 0 - 1 := congrFun hv 0
        simp [twistLinEquiv, splitVecEquiv, F, hv0]
      · have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp [twistLinEquiv, splitVecEquiv]
  refine ⟨F, G, hFG, hFG.symm, ?_⟩
  intro hFF
  have hEq : F = G :=
    graph_injective (((isTwistEquiv_iff le_rfl le_rfl F F).mp hFF).symm.trans
      ((isTwistEquiv_iff le_rfl le_rfl F G).mp hFG))
  have h0 : F 0 0 = G 0 0 := congrFun (congrFun hEq 0) 0
  have h1 : (1 : ZMod 3) = -1 := by simpa [F, G] using h0
  have h2 : (2 : ZMod 3) = 0 := by
    have : (1 : ZMod 3) + 1 = 0 := by rw [← add_neg_cancel (1 : ZMod 3), ← h1]
    simpa [one_add_one_eq_two] using this
  have hval : ((2 : ℕ) : ZMod 3).val = 0 := by simpa using congrArg ZMod.val h2
  rw [ZMod.val_natCast] at hval
  omega

end TwistMatrix

section TwistTheorem

variable {K : Type*} [Field K] {n m t : ℕ}

/-- The $t$-twisted map `G(x, y) = (T_y⁻¹(x), U(T_y⁻¹(x), y))` constructed from `T, U` when
`T_y` is bijective for every `y` (Theorem 1). -/
noncomputable def twistedMapOf (htn : t ≤ n) (htm : t ≤ m)
    (T : (Fin t → K) → (Fin (n - t) → K) → (Fin t → K))
    (U : (Fin t → K) → (Fin (n - t) → K) → (Fin (m - t) → K))
    (hT : ∀ y, Function.Bijective (fun x ↦ T x y)) :
    (Fin n → K) → (Fin m → K) :=
  combineMap htn htm
    (fun x y ↦ (Equiv.ofBijective (fun x' ↦ T x' y) (hT y)).symm x)
    (fun x y ↦ U ((Equiv.ofBijective (fun x' ↦ T x' y) (hT y)).symm x) y)

/-- Theorem 1 (`\label{rem:Tinvertible}`, part 1): If `T_y : K^t → K^t` is bijective for every
`y ∈ K^{n-t}`, then `M_t(graph F) = graph G` where `G(x, y) = (T_y⁻¹(x), U(T_y⁻¹(x), y))`. -/
theorem twist_graph_eq (htn : t ≤ n) (htm : t ≤ m)
    (T : (Fin t → K) → (Fin (n - t) → K) → (Fin t → K))
    (U : (Fin t → K) → (Fin (n - t) → K) → (Fin (m - t) → K))
    (hT : ∀ y, Function.Bijective (fun x ↦ T x y)) :
    IsTwistEquiv htn htm (combineMap htn htm T U) (twistedMapOf htn htm T U hT) := by
  ext ⟨u, v⟩
  simp only [Set.mem_image, mem_graph_iff, Prod.exists]
  constructor
  · rintro ⟨z, w, rfl, hpair⟩
    set p := splitVecEquiv K htn z
    have hz : z = (splitVecEquiv K htn).symm (p.1, p.2) := by simp [p]
    have hF : combineMap htn htm T U z = (splitVecEquiv K htm).symm (T p.1 p.2, U p.1 p.2) := rfl
    rw [hF, hz, twistLinEquiv_apply_split] at hpair
    have hu : (splitVecEquiv K htn).symm (T p.1 p.2, p.2) = u := congrArg Prod.fst hpair
    have hv : (splitVecEquiv K htm).symm (p.1, U p.1 p.2) = v := congrArg Prod.snd hpair
    rw [← hu, ← hv, twistedMapOf, combineMap]
    simp only [LinearEquiv.apply_symm_apply]
    have hinv : (Equiv.ofBijective (fun x' ↦ T x' p.2) (hT p.2)).symm (T p.1 p.2) = p.1 :=
      (Equiv.ofBijective (fun x' ↦ T x' p.2) (hT p.2)).symm_apply_apply p.1
    rw [hinv]
  · intro hv
    set q := splitVecEquiv K htn u
    let x₀ := (Equiv.ofBijective (fun x' ↦ T x' q.2) (hT q.2)).symm q.1
    have hTx₀ : T x₀ q.2 = q.1 :=
      (Equiv.ofBijective (fun x' ↦ T x' q.2) (hT q.2)).apply_symm_apply q.1
    refine ⟨(splitVecEquiv K htn).symm (x₀, q.2),
      combineMap htn htm T U ((splitVecEquiv K htn).symm (x₀, q.2)), rfl, ?_⟩
    have hF : combineMap htn htm T U ((splitVecEquiv K htn).symm (x₀, q.2)) =
        (splitVecEquiv K htm).symm (T x₀ q.2, U x₀ q.2) := by
      simp [combineMap]
    rw [hF, twistLinEquiv_apply_split, hTx₀]
    refine Prod.ext (by simp [q]) ?_
    rw [hv, twistedMapOf, combineMap]

/-- Theorem 1 (`\label{rem:Tdegree}`, sharp bound for all `0 ≤ t ≤ min(n, m)`): If the algebraic
degree of `(x, y) ↦ T_y⁻¹(x)` is `d` and the algebraic degree of `U` is `d'`, then the algebraic
degree of `(x, y) ↦ U(T_y⁻¹(x), y)` is at most `max d 1 * d'`. -/
theorem twist_algDeg_snd_le_max [Finite K] (htn : t ≤ n)
    (T : (Fin t → K) → (Fin (n - t) → K) → (Fin t → K))
    (U : (Fin t → K) → (Fin (n - t) → K) → (Fin (m - t) → K))
    (hT : ∀ y, Function.Bijective (fun x ↦ T x y)) :
    let Tinv : (Fin n → K) → (Fin t → K) := fun z ↦
      let p := splitVecEquiv K htn z
      (Equiv.ofBijective (fun x' ↦ T x' p.2) (hT p.2)).symm p.1
    let Uflat : (Fin n → K) → (Fin (m - t) → K) := fun z ↦
      let p := splitVecEquiv K htn z
      U p.1 p.2
    algDeg (fun z ↦
      let p := splitVecEquiv K htn z
      U (Tinv z) p.2) ≤ max (algDeg Tinv) 1 * algDeg Uflat := by
  intro Tinv Uflat
  let H : (Fin n → K) → (Fin n → K) := fun z ↦
    (splitVecEquiv K htn).symm (Tinv z, (splitVecEquiv K htn z).2)
  have hcomp : (fun z ↦ U (Tinv z) (splitVecEquiv K htn z).2) = Uflat ∘ H := by
    ext z i
    simp [Uflat, H]
  have hHdeg : algDeg H ≤ max (algDeg Tinv) 1 := by
    rw [algDeg_le_iff]
    intro k
    by_cases hk : k.1 < t
    · have hc : coord H k = coord Tinv ⟨k.1, hk⟩ := by
        ext z
        simp [coord_apply, H, splitVecEquiv_symm_apply_lt K htn _ k hk]
      rw [hc]
      exact le_trans (algDegScalar_le_algDeg Tinv ⟨k.1, hk⟩) (le_max_left _ _)
    · have hc : coord H k = fun z ↦ z k := by
        ext z
        simp only [coord_apply, H, splitVecEquiv_symm_apply_ge K htn _ k hk,
          splitVecEquiv_apply_snd]
        congr 1; ext; dsimp only; omega
      rw [hc, algDegScalar_coord]
      exact le_max_right _ _
  rw [hcomp]
  calc
    algDeg (Uflat ∘ H) ≤ algDeg Uflat * algDeg H := algDeg_comp_le Uflat H
    _ ≤ algDeg Uflat * max (algDeg Tinv) 1 := Nat.mul_le_mul_left _ hHdeg
    _ = max (algDeg Tinv) 1 * algDeg Uflat := Nat.mul_comm _ _

/-- When `1 ≤ t`, the inverse family `(x, y) ↦ T_y⁻¹(x)` is non-constant, so its algebraic degree
is at least `1`. -/
theorem one_le_algDeg_twistInv [Finite K] (htn : t ≤ n) (ht : 1 ≤ t)
    (T : (Fin t → K) → (Fin (n - t) → K) → (Fin t → K))
    (hT : ∀ y, Function.Bijective (fun x ↦ T x y)) :
    1 ≤ algDeg (fun z : Fin n → K ↦
      let p := splitVecEquiv K htn z
      (Equiv.ofBijective (fun x' ↦ T x' p.2) (hT p.2)).symm p.1) := by
  classical
  let Tinv : (Fin n → K) → (Fin t → K) := fun z ↦
    let p := splitVecEquiv K htn z
    (Equiv.ofBijective (fun x' ↦ T x' p.2) (hT p.2)).symm p.1
  let i₀ : Fin t := ⟨0, ht⟩
  let x₀ : Fin t → K := 0
  let x₁ : Fin t → K := Pi.single i₀ 1
  have hxne : x₀ ≠ x₁ := by
    intro heq
    have h0 := congrFun heq i₀
    simp [x₀, x₁] at h0
  let e := Equiv.ofBijective (fun x' ↦ T x' (0 : Fin (n - t) → K)) (hT 0)
  have hne : e.symm x₀ ≠ e.symm x₁ := fun h ↦ hxne (e.symm.injective h)
  obtain ⟨j, hj⟩ : ∃ j : Fin t, e.symm x₀ j ≠ e.symm x₁ j := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  have hjpos : 1 ≤ algDegScalar (coord Tinv j) := by
    by_contra hlt
    have h0 : algDegScalar (coord Tinv j) = 0 := by omega
    obtain ⟨c, hc⟩ := (algDegScalar_eq_zero_iff_const (coord Tinv j)).mp h0
    have hval0 : e.symm x₀ j = c := by
      simpa [Tinv, coord_apply, e] using hc ((splitVecEquiv K htn).symm (x₀, 0))
    have hval1 : e.symm x₁ j = c := by
      simpa [Tinv, coord_apply, e] using hc ((splitVecEquiv K htn).symm (x₁, 0))
    exact hj (hval0.trans hval1.symm)
  exact le_trans hjpos (algDegScalar_le_algDeg Tinv j)

/-- Theorem 1 (`\label{rem:Tdegree}`, part 2, literal bound for `1 ≤ t`): If `1 ≤ t`, the
algebraic degree of `(x, y) ↦ U(T_y⁻¹(x), y)` is at most `d * d'`, where `d = deg(T_y⁻¹(x))` and
`d' = deg(U)`. -/
theorem twist_algDeg_snd_le [Finite K] (htn : t ≤ n) (ht : 1 ≤ t)
    (T : (Fin t → K) → (Fin (n - t) → K) → (Fin t → K))
    (U : (Fin t → K) → (Fin (n - t) → K) → (Fin (m - t) → K))
    (hT : ∀ y, Function.Bijective (fun x ↦ T x y)) :
    let Tinv : (Fin n → K) → (Fin t → K) := fun z ↦
      let p := splitVecEquiv K htn z
      (Equiv.ofBijective (fun x' ↦ T x' p.2) (hT p.2)).symm p.1
    let Uflat : (Fin n → K) → (Fin (m - t) → K) := fun z ↦
      let p := splitVecEquiv K htn z
      U p.1 p.2
    algDeg (fun z ↦
      let p := splitVecEquiv K htn z
      U (Tinv z) p.2) ≤ algDeg Tinv * algDeg Uflat := by
  intro Tinv Uflat
  have h1 : 1 ≤ algDeg Tinv := one_le_algDeg_twistInv htn ht T hT
  have hmax := twist_algDeg_snd_le_max htn T U hT
  dsimp only at hmax
  change algDeg (fun z ↦ U (Tinv z) (splitVecEquiv K htn z).2) ≤
    max (algDeg Tinv) 1 * algDeg Uflat at hmax
  rwa [Nat.max_eq_left h1] at hmax

/-- Formalization note on Theorem 1: for the boundary case $t = 0$ allowed
by Definition 2 ($0 \le t \le \min(n, m)$), the empty tuple map $T_y^{-1} : \mathbb{F}_q^0 \to
\mathbb{F}_q^0$ has algebraic degree $d = 0$, so $d \cdot d' = 0$ fails when $d' \ge 1$
(witnessed by $n = m = 1, t = 0, K = \mathbb{F}_2, U(\emptyset, y) = y$). -/
theorem twist_algDeg_zero_counterexample :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = 2 ∧
      ∃ (T : (Fin 0 → K) → (Fin 1 → K) → (Fin 0 → K))
        (U : (Fin 0 → K) → (Fin 1 → K) → (Fin 1 → K))
        (hT : ∀ y, Function.Bijective (fun x ↦ T x y)),
        let Tinv : (Fin 1 → K) → (Fin 0 → K) := fun z ↦
          let p := splitVecEquiv K (Nat.zero_le 1) z
          (Equiv.ofBijective (fun x' ↦ T x' p.2) (hT p.2)).symm p.1
        let Uflat : (Fin 1 → K) → (Fin 1 → K) := fun z ↦
          let p := splitVecEquiv K (Nat.zero_le 1) z
          U p.1 p.2
        algDeg Tinv = 0 ∧ algDeg Uflat = 1 ∧
        algDeg (fun z ↦ U (Tinv z) (splitVecEquiv K (Nat.zero_le 1) z).2) = 1 ∧
        ¬ (algDeg (fun z ↦ U (Tinv z) (splitVecEquiv K (Nat.zero_le 1) z).2) ≤
            algDeg Tinv * algDeg Uflat) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨ZMod 2, inferInstance, inferInstance, by simp, ?_⟩
  let T : (Fin 0 → ZMod 2) → (Fin 1 → ZMod 2) → (Fin 0 → ZMod 2) := fun x _ ↦ x
  let U : (Fin 0 → ZMod 2) → (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2) := fun _ y ↦ y
  have hT : ∀ y, Function.Bijective (fun x ↦ T x y) := fun _ ↦ Function.bijective_id
  refine ⟨T, U, hT, ?_⟩
  dsimp only
  have hdeg0 : algDeg (fun z : Fin 1 → ZMod 2 ↦
      let p := splitVecEquiv (ZMod 2) (Nat.zero_le 1) z
      (Equiv.ofBijective (fun x' ↦ T x' p.2) (hT p.2)).symm p.1) = 0 :=
    algDeg_fin_zero _
  have hUeq : (fun z : Fin 1 → ZMod 2 ↦ U
      ((Equiv.ofBijective (fun x' ↦ T x' (splitVecEquiv (ZMod 2) (Nat.zero_le 1) z).2)
        (hT (splitVecEquiv (ZMod 2) (Nat.zero_le 1) z).2)).symm
          (splitVecEquiv (ZMod 2) (Nat.zero_le 1) z).1)
      (splitVecEquiv (ZMod 2) (Nat.zero_le 1) z).2) = id := by
    ext z i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [U, splitVecEquiv]
  have hid1 : algDeg (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) = 1 := by
    have hcoord0 : coord (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) 0 = fun z ↦ z 0 := rfl
    have h0 : algDegScalar (coord (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) 0) = 1 := by
      rw [hcoord0, algDegScalar_coord]
    apply le_antisymm
    · rw [algDeg_le_iff]
      intro i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi; exact le_of_eq h0
    · have hle := algDegScalar_le_algDeg (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) 0
      rw [h0] at hle
      exact hle
  rw [hdeg0, hUeq, hid1]
  omega

end TwistTheorem

section QuadraticTwisting

variable {K : Type*} [Field K] {n m t : ℕ}

/-- Section 2.2.1: If `T(x, y) = ℓ(x) + φ(y)` with `ℓ` a linear bijection and `φ` affine, then
`T_y` is bijective with inverse `T_y⁻¹(x) = ℓ⁻¹(x) - ℓ⁻¹(φ(y))`. -/
theorem affineTwist_bijective (ℓ : (Fin t → K) ≃ₗ[K] (Fin t → K))
    (φ : (Fin (n - t) → K) →ᵃ[K] (Fin t → K)) (y : Fin (n - t) → K) :
    Function.Bijective (fun x ↦ ℓ x + φ y) := by
  refine ⟨fun x₁ x₂ h ↦ ℓ.injective (add_right_cancel h), fun u ↦ ?_⟩
  refine ⟨ℓ.symm u - ℓ.symm (φ y), ?_⟩
  simp [map_sub]

/-- Section 2.2.1: Twisting with affine `T(x, y) = ℓ(x) + φ(y)` produces a function `G` that is
EA equivalent to `F`, explicitly `G = F ∘ A + B` where `A(x, y) = (ℓ⁻¹(x) - ℓ⁻¹(φ(y)), y)` is an
affine bijection and `B(x, y) = (ℓ⁻¹(x) - ℓ⁻¹(φ(y)) - x, 0)` is affine. -/
theorem twist_of_affine_isEAEquiv (htn : t ≤ n) (htm : t ≤ m)
    (ℓ : (Fin t → K) ≃ₗ[K] (Fin t → K))
    (φ : (Fin (n - t) → K) →ᵃ[K] (Fin t → K))
    (U : (Fin t → K) → (Fin (n - t) → K) → (Fin (m - t) → K)) :
    let T := fun x y ↦ ℓ x + φ y
    let F := combineMap htn htm T U
    let G := twistedMapOf htn htm T U (affineTwist_bijective ℓ φ)
    IsEAEquiv F G := by
  intro T F G
  let linA : ((Fin t → K) × (Fin (n - t) → K)) ≃ₗ[K] ((Fin t → K) × (Fin (n - t) → K)) :=
    { toFun := fun p ↦ (ℓ.symm p.1 - ℓ.symm (φ.linear p.2), p.2)
      invFun := fun q ↦ (ℓ q.1 + φ.linear q.2, q.2)
      map_add' := fun p q ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · simp [map_add, sub_add_sub_comm]
        · rfl
      map_smul' := fun c p ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · simp [map_smul, smul_sub]
        · rfl
      left_inv := fun ⟨x, y⟩ ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · simp [map_sub]
        · rfl
      right_inv := fun ⟨x, y⟩ ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · simp [map_add]
        · rfl }
  let A_split : ((Fin t → K) × (Fin (n - t) → K)) ≃ᵃ[K] ((Fin t → K) × (Fin (n - t) → K)) :=
    AffineEquiv.mk' (fun p ↦ (ℓ.symm p.1 - ℓ.symm (φ p.2), p.2)) linA (0, 0) (fun ⟨x, y⟩ ↦ by
      have hφ : φ y = φ.linear y + φ 0 := by simpa using φ.map_vadd (0 : Fin (n - t) → K) y
      have hsub : ((x, y) : (Fin t → K) × (Fin (n - t) → K)) -ᵥ (0, 0) = (x, y) := by simp
      rw [hsub]
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · simp only [linA, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hφ, map_add,
          map_zero, zero_sub, vadd_eq_add, Prod.fst_add, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
        ring
      · simp [linA])
  let A₂ : (Fin n → K) ≃ᵃ[K] (Fin n → K) :=
    (splitVecEquiv K htn).toAffineEquiv.trans
      (A_split.trans (splitVecEquiv K htn).symm.toAffineEquiv)
  let B_lin : ((Fin t → K) × (Fin (n - t) → K)) →ₗ[K] ((Fin t → K) × (Fin (m - t) → K)) :=
    { toFun := fun p ↦ (ℓ.symm p.1 - ℓ.symm (φ.linear p.2) - p.1, 0)
      map_add' := fun p q ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.sub_apply, Pi.add_apply]
          ring
        · simp
      map_smul' := fun c p ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.sub_apply, Pi.smul_apply,
            RingHom.id_apply, smul_eq_mul]
          ring
        · simp }
  let B_split : ((Fin t → K) × (Fin (n - t) → K)) →ᵃ[K] ((Fin t → K) × (Fin (m - t) → K)) :=
    { toFun := fun p ↦ (ℓ.symm p.1 - ℓ.symm (φ p.2) - p.1, 0)
      linear := B_lin
      map_vadd' := fun p v ↦ by
        have hφ : φ (v.2 + p.2) = φ.linear v.2 + φ p.2 := by
          simpa [vadd_eq_add] using φ.map_vadd p.2 v.2
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · simp only [B_lin, LinearMap.coe_mk, AddHom.coe_mk, vadd_eq_add, Prod.fst_add,
            Prod.snd_add, hφ, map_add, Pi.sub_apply, Pi.add_apply]
          ring
        · simp [B_lin] }
  let B : (Fin n → K) →ᵃ[K] (Fin m → K) :=
    (splitVecEquiv K htm).symm.toAffineEquiv.toAffineMap.comp
      (B_split.comp (splitVecEquiv K htn).toAffineEquiv.toAffineMap)
  rw [isEAEquiv_iff]
  refine ⟨AffineEquiv.refl K _, A₂, B, ?_⟩
  ext z i
  set p := splitVecEquiv K htn z
  have hinv : (Equiv.ofBijective (fun x' ↦ T x' p.2) (affineTwist_bijective ℓ φ p.2)).symm p.1 =
      ℓ.symm p.1 - ℓ.symm (φ p.2) := by
    apply (Equiv.ofBijective (fun x' ↦ T x' p.2) (affineTwist_bijective ℓ φ p.2)).injective
    rw [Equiv.apply_symm_apply]
    change p.1 = ℓ (ℓ.symm p.1 - ℓ.symm (φ p.2)) + φ p.2
    simp [map_sub]
  have hA₂ : splitVecEquiv K htn (A₂ z) = (ℓ.symm p.1 - ℓ.symm (φ p.2), p.2) := by
    change splitVecEquiv K htn ((splitVecEquiv K htn).symm (A_split p)) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hFA₂ : F (A₂ z) =
      (splitVecEquiv K htm).symm (p.1, U (ℓ.symm p.1 - ℓ.symm (φ p.2)) p.2) := by
    unfold F combineMap
    rw [hA₂]
    apply congrArg (splitVecEquiv K htm).symm
    refine Prod.ext (funext fun j ↦ ?_) rfl
    change ℓ (ℓ.symm p.1 - ℓ.symm (φ p.2)) j + φ p.2 j = p.1 j
    simp [map_sub]
  have hB : B z = (splitVecEquiv K htm).symm (ℓ.symm p.1 - ℓ.symm (φ p.2) - p.1, 0) := rfl
  have hG : G z = (splitVecEquiv K htm).symm
      (ℓ.symm p.1 - ℓ.symm (φ p.2), U (ℓ.symm p.1 - ℓ.symm (φ p.2)) p.2) := by
    unfold G twistedMapOf combineMap
    dsimp only
    rw [hinv]
  suffices hvec : G z = F (A₂ z) + B z by
    change G z i = (F (A₂ z) + B z) i
    rw [hvec]
  rw [hG, hFA₂, hB, ← map_add]
  apply congrArg (splitVecEquiv K htm).symm
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · simp
  · simp

/-- Formalization note on Section 2.2.1: when $T(x, y) = \ell(x) + \varphi(y)$ is affine, the
$t$-twisted map $G$ is EA equivalent to $F$ via $G = F \circ A + B$, but in general $G \neq F \circ
A$ (witnessed by $n = m = t = 1, K = \mathbb{F}_2, \ell = \mathrm{id}, \varphi = 1$). -/
theorem twist_of_affine_ne_comp_counterexample :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = 2 ∧
      ∃ (ℓ : (Fin 1 → K) ≃ₗ[K] (Fin 1 → K))
        (φ : (Fin 0 → K) →ᵃ[K] (Fin 1 → K))
        (U : (Fin 1 → K) → (Fin 0 → K) → (Fin 0 → K)),
        let F := combineMap (n := 1) (m := 1) (t := 1) le_rfl le_rfl (fun x y ↦ ℓ x + φ y) U
        let G := twistedMapOf (n := 1) (m := 1) (t := 1) le_rfl le_rfl
          (fun x y ↦ ℓ x + φ y) U (affineTwist_bijective (n := 1) ℓ φ)
        let A : (Fin 1 → K) → (Fin 1 → K) := fun z ↦
          let p := splitVecEquiv K le_rfl z
          (splitVecEquiv K le_rfl).symm (ℓ.symm p.1 - ℓ.symm (φ p.2), p.2)
        G ≠ F ∘ A := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨ZMod 2, inferInstance, inferInstance, by simp, ?_⟩
  let ℓ : (Fin 1 → ZMod 2) ≃ₗ[ZMod 2] (Fin 1 → ZMod 2) := LinearEquiv.refl (ZMod 2) _
  let φ : (Fin 0 → ZMod 2) →ᵃ[ZMod 2] (Fin 1 → ZMod 2) :=
    AffineMap.const (ZMod 2) (Fin 0 → ZMod 2) (fun _ ↦ 1)
  let U : (Fin 1 → ZMod 2) → (Fin 0 → ZMod 2) → (Fin 0 → ZMod 2) := fun _ _ ↦ Fin.elim0
  refine ⟨ℓ, φ, U, ?_⟩
  dsimp only
  intro hEq
  let F := combineMap (n := 1) (m := 1) (t := 1) le_rfl le_rfl (fun x y ↦ ℓ x + φ y) U
  let G := twistedMapOf (n := 1) (m := 1) (t := 1) le_rfl le_rfl
    (fun x y ↦ ℓ x + φ y) U (affineTwist_bijective (n := 1) ℓ φ)
  let A : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2) := fun z ↦
    let p := splitVecEquiv (ZMod 2) le_rfl z
    (splitVecEquiv (ZMod 2) le_rfl).symm (ℓ.symm p.1 - ℓ.symm (φ p.2), p.2)
  have h0 : G 0 0 = (F ∘ A) 0 0 := congrFun (congrFun hEq 0) 0
  have hinv : (Equiv.ofBijective
      (fun x' ↦ ℓ x' + φ (splitVecEquiv (ZMod 2) (t := 1) (n := 1) le_rfl 0).2)
      (affineTwist_bijective (n := 1) ℓ φ
        (splitVecEquiv (ZMod 2) (t := 1) (n := 1) le_rfl 0).2)).symm
        (splitVecEquiv (ZMod 2) (t := 1) (n := 1) le_rfl 0).1 =
      (fun _ ↦ (1 : ZMod 2)) := by
    apply (Equiv.ofBijective _ (affineTwist_bijective (n := 1) ℓ φ _)).injective
    rw [Equiv.apply_symm_apply]
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change (0 : ZMod 2) = 1 + 1
    exact (CharTwo.add_self_eq_zero (1 : ZMod 2)).symm
  have hG0 : G 0 0 = 1 := by
    have h1 : G 0 = (splitVecEquiv (ZMod 2) le_rfl).symm (fun _ ↦ 1, Fin.elim0) := by
      unfold G twistedMapOf combineMap
      dsimp only
      rw [hinv]
    rw [h1]
    simp [splitVecEquiv]
  have hFA0 : (F ∘ A) 0 0 = 0 := by
    have hA0 : A 0 =
        (splitVecEquiv (ZMod 2) le_rfl).symm (fun _ ↦ (0 : ZMod 2) - 1, Fin.elim0) := by
      apply congrArg (splitVecEquiv (ZMod 2) le_rfl).symm
      refine Prod.ext (funext fun _ ↦ ?_) (funext fun i ↦ Fin.elim0 i)
      simp [ℓ, φ]
    have hF0 : F (A 0) =
        (splitVecEquiv (ZMod 2) le_rfl).symm (fun _ ↦ ((0 : ZMod 2) - 1) + 1, Fin.elim0) := by
      unfold F combineMap
      rw [hA0, LinearEquiv.apply_symm_apply]
      rfl
    change F (A 0) 0 = 0
    rw [hF0]
    simp only [splitVecEquiv, LinearEquiv.coe_symm_mk, Fin.val_zero, zero_lt_one, ↓reduceDIte]
    ring
  rw [hG0, hFA0] at h0
  exact one_ne_zero h0

/-- Section 2.2.2: For $T(x, y) = \ell(x) + \mathfrak{q}(y)$ with $\ell$ a linear bijection and
arbitrary $\mathfrak{q}$, $T_y$ is bijective with inverse $T_y^{-1}(x) = \ell^{-1}(x) -
\ell^{-1}(\mathfrak{q}(y))$. -/
theorem quadTwist_bijective (ℓ : (Fin t → K) ≃ₗ[K] (Fin t → K))
    (q : (Fin (n - t) → K) → (Fin t → K)) (y : Fin (n - t) → K) :
    Function.Bijective (fun x ↦ ℓ x + q y) := by
  refine ⟨fun x₁ x₂ h ↦ ℓ.injective (add_right_cancel h), fun u ↦ ?_⟩
  refine ⟨ℓ.symm u - ℓ.symm (q y), ?_⟩
  simp [map_sub]

theorem quadTwist_symm_apply (ℓ : (Fin t → K) ≃ₗ[K] (Fin t → K))
    (q : (Fin (n - t) → K) → (Fin t → K)) (x : Fin t → K) (y : Fin (n - t) → K) :
    (Equiv.ofBijective (fun x' ↦ ℓ x' + q y) (quadTwist_bijective ℓ q y)).symm x =
      ℓ.symm x - ℓ.symm (q y) := by
  apply (Equiv.ofBijective (fun x' ↦ ℓ x' + q y) (quadTwist_bijective ℓ q y)).injective
  rw [Equiv.apply_symm_apply]
  change x = ℓ (ℓ.symm x - ℓ.symm (q y)) + q y
  simp [map_sub]

/-- Section 2.2.2: If `algDeg q ≤ 2` and `T(x, y) = ℓ(x) + q(y)`, then `T_y⁻¹(x)` has algebraic
degree at most `2`. -/
theorem quadTwist_inv_algDeg_le_two [Finite K] (htn : t ≤ n)
    (ℓ : (Fin t → K) ≃ₗ[K] (Fin t → K))
    (q : (Fin (n - t) → K) → (Fin t → K)) (hq : algDeg q ≤ 2) :
    algDeg (fun z : Fin n → K ↦
      let p := splitVecEquiv K htn z
      ℓ.symm p.1 - ℓ.symm (q p.2)) ≤ 2 := by
  let proj₁ : (Fin n → K) →ᵃ[K] (Fin t → K) :=
    (LinearMap.fst K _ _).toAffineMap.comp (splitVecEquiv K htn).toAffineEquiv.toAffineMap
  let proj₂ : (Fin n → K) →ᵃ[K] (Fin (n - t) → K) :=
    (LinearMap.snd K _ _).toAffineMap.comp (splitVecEquiv K htn).toAffineEquiv.toAffineMap
  let L₁ : (Fin n → K) →ᵃ[K] (Fin t → K) := ℓ.symm.toAffineEquiv.toAffineMap.comp proj₁
  let Q₂ : (Fin n → K) → (Fin t → K) := ℓ.symm.toAffineEquiv.toAffineMap ∘ q ∘ proj₂
  have hL₁ : algDeg L₁ ≤ 1 := algDeg_affineMap_le_one L₁
  have hQ₂ : algDeg Q₂ ≤ 2 := by
    calc
      algDeg Q₂ ≤ algDeg (q ∘ proj₂) := algDeg_comp_affineMap_left_le _ _
      _ ≤ algDeg q * algDeg proj₂ := algDeg_comp_le q proj₂
      _ ≤ 2 * 1 := Nat.mul_le_mul hq (algDeg_affineMap_le_one proj₂)
      _ = 2 := Nat.mul_one 2
  rw [algDeg_le_iff]
  intro i
  have hc : coord (fun z : Fin n → K ↦
      let p := splitVecEquiv K htn z
      ℓ.symm p.1 - ℓ.symm (q p.2)) i = coord L₁ i - coord Q₂ i := rfl
  rw [hc]
  refine le_trans (algDegScalar_sub_le _ _) (max_le ?_ ?_)
  · exact le_trans (algDegScalar_le_algDeg L₁ i) (le_trans hL₁ (by omega))
  · exact le_trans (algDegScalar_le_algDeg Q₂ i) hQ₂

/-- Section 2.2.2: If `T(x, y) = ℓ(x) + q(y)` with `algDeg q ≤ 2` and `algDeg U ≤ 2`, then the
$t$-twisted map `G` has algebraic degree at most `4`. -/
theorem quadTwist_algDeg_le_four [Finite K] (htn : t ≤ n) (htm : t ≤ m)
    (ℓ : (Fin t → K) ≃ₗ[K] (Fin t → K))
    (q : (Fin (n - t) → K) → (Fin t → K)) (hq : algDeg q ≤ 2)
    (U : (Fin t → K) → (Fin (n - t) → K) → (Fin (m - t) → K))
    (hU : algDeg (fun z : Fin n → K ↦ let p := splitVecEquiv K htn z; U p.1 p.2) ≤ 2) :
    algDeg (twistedMapOf htn htm (fun x y ↦ ℓ x + q y) U (quadTwist_bijective ℓ q)) ≤ 4 := by
  let G := twistedMapOf htn htm (fun x y ↦ ℓ x + q y) U (quadTwist_bijective ℓ q)
  let Tinv : (Fin n → K) → (Fin t → K) := fun z ↦
    let p := splitVecEquiv K htn z
    (Equiv.ofBijective (fun x' ↦ ℓ x' + q p.2) (quadTwist_bijective ℓ q p.2)).symm p.1
  have hTinv_eq : Tinv = fun z ↦
      let p := splitVecEquiv K htn z
      ℓ.symm p.1 - ℓ.symm (q p.2) := by
    ext z i
    exact congrFun (quadTwist_symm_apply ℓ q _ _) i
  have hTinv_deg : algDeg Tinv ≤ 2 := by
    rw [hTinv_eq]
    exact quadTwist_inv_algDeg_le_two htn ℓ q hq
  have hUtw_deg : algDeg (fun z ↦ U (Tinv z) (splitVecEquiv K htn z).2) ≤ 4 := by
    have h1 := twist_algDeg_snd_le_max htn (fun x y ↦ ℓ x + q y) U (quadTwist_bijective ℓ q)
    refine le_trans h1 ?_
    have hmax : max (algDeg Tinv) 1 ≤ 2 := max_le hTinv_deg (by omega)
    exact le_trans (Nat.mul_le_mul hmax hU) (by decide)
  rw [algDeg_le_iff]
  intro k
  by_cases hk : k.1 < t
  · have hc : coord G k = coord Tinv ⟨k.1, hk⟩ := by
      ext z
      simp [coord_apply, G, twistedMapOf, combineMap, Tinv,
        splitVecEquiv_symm_apply_lt K htm _ k hk]
    rw [hc]
    exact le_trans (algDegScalar_le_algDeg Tinv ⟨k.1, hk⟩) (le_trans hTinv_deg (by omega))
  · have hc : coord G k = coord (fun z ↦ U (Tinv z) (splitVecEquiv K htn z).2)
        ⟨k.1 - t, by omega⟩ := by
      ext z
      simp [coord_apply, G, twistedMapOf, combineMap, Tinv,
        splitVecEquiv_symm_apply_ge K htm _ k hk]
    rw [hc]
    exact le_trans (algDegScalar_le_algDeg _ ⟨k.1 - t, by omega⟩) hUtw_deg

end QuadraticTwisting

section GenericScheme

/-- Section 3.1: Generic multivariate CCZ scheme constructed from a
central map `F = (T, U)` admitting a $t$-twist (`T_y` bijective for all `y`) and two secret affine
bijections `A₁` of `K^m` and `A₂` of `K^n`. -/
structure GenericCCZScheme (K : Type*) [Field K] (n m t : ℕ) (htn : t ≤ n) (htm : t ≤ m) where
  /-- First block `T : K^t × K^{n-t} → K^t` of the central map `F`. -/
  T : (Fin t → K) → (Fin (n - t) → K) → (Fin t → K)
  /-- Second block `U : K^t × K^{n-t} → K^{m-t}` of the central map `F`. -/
  U : (Fin t → K) → (Fin (n - t) → K) → (Fin (m - t) → K)
  /-- Invertibility of `T_y : K^t → K^t` for every fixed `y ∈ K^{n-t}`. -/
  T_bijective : ∀ y, Function.Bijective (fun x ↦ T x y)
  /-- Outer affine bijection `A₁ : K^m ≃ᵃ[K] K^m`. -/
  A₁ : (Fin m → K) ≃ᵃ[K] (Fin m → K)
  /-- Inner affine bijection `A₂ : K^n ≃ᵃ[K] K^n`. -/
  A₂ : (Fin n → K) ≃ᵃ[K] (Fin n → K)

namespace GenericCCZScheme

variable {K : Type*} [Field K] {n m t : ℕ} {htn : t ≤ n} {htm : t ≤ m}

/-- The secret central map `F(x, y) = (T(x, y), U(x, y))`. -/
def centralMap (S : GenericCCZScheme K n m t htn htm) : (Fin n → K) → (Fin m → K) :=
  combineMap htn htm S.T S.U

/-- The $t$-twisted map `G(x, y) = (T_y⁻¹(x), U(T_y⁻¹(x), y))`. -/
noncomputable def twistedMap (S : GenericCCZScheme K n m t htn htm) : (Fin n → K) → (Fin m → K) :=
  twistedMapOf htn htm S.T S.U S.T_bijective

theorem twistedMap_apply (S : GenericCCZScheme K n m t htn htm) (z : Fin n → K) :
    S.twistedMap z =
      combineMap htn htm
        (fun x y ↦ (Equiv.ofBijective (fun x' ↦ S.T x' y) (S.T_bijective y)).symm x)
        (fun x y ↦ S.U ((Equiv.ofBijective (fun x' ↦ S.T x' y) (S.T_bijective y)).symm x) y) z := by
  rfl

/-- The public key map `G_pub = A₁ ∘ G ∘ A₂`. -/
noncomputable def publicMap (S : GenericCCZScheme K n m t htn htm) : (Fin n → K) → (Fin m → K) :=
  S.A₁ ∘ S.twistedMap ∘ S.A₂

theorem publicMap_apply (S : GenericCCZScheme K n m t htn htm) (z : Fin n → K) :
    S.publicMap z = S.A₁ (S.twistedMap (S.A₂ z)) := by
  rfl

/-- The central map `F` and public map `G_pub` are CCZ equivalent. -/
theorem publicMap_isCCZEquiv_centralMap (S : GenericCCZScheme K n m t htn htm) :
    IsCCZEquiv S.centralMap S.publicMap := by
  have h1 : IsCCZEquiv S.centralMap S.twistedMap :=
    (twist_graph_eq htn htm S.T S.U S.T_bijective).toCCZ
  have h2 : IsAffineEquiv S.twistedMap S.publicMap :=
    (isAffineEquiv_iff _ _).mpr ⟨S.A₁, S.A₂, rfl⟩
  exact isCCZEquiv_trans h1 h2.toEA.toCCZ

/-- Section 3.1 (Encryption): Decryption set computed from ciphertext `c ∈ K^m` via steps 1–4. -/
def decryptSet (S : GenericCCZScheme K n m t htn htm) (c : Fin m → K) : Set (Fin n → K) :=
  let c' := splitVecEquiv K htm (S.A₁.symm c)
  { z | ∃ y : Fin (n - t) → K,
      S.U c'.1 y = c'.2 ∧ z = S.A₂.symm ((splitVecEquiv K htn).symm (S.T c'.1 y, y)) }

/-- Section 3.1 (Decryption correctness): `decryptSet c` is the exact preimage set
`{ z | G_pub z = c }`. -/
theorem mem_decryptSet_iff (S : GenericCCZScheme K n m t htn htm) (c : Fin m → K)
    (z : Fin n → K) :
    z ∈ S.decryptSet c ↔ S.publicMap z = c := by
  set c' := splitVecEquiv K htm (S.A₁.symm c)
  constructor
  · rintro ⟨y, hyU, rfl⟩
    simp only [publicMap, Function.comp_apply, AffineEquiv.apply_symm_apply]
    have hG : S.twistedMap ((splitVecEquiv K htn).symm (S.T c'.1 y, y)) =
        (splitVecEquiv K htm).symm (c'.1, c'.2) := by
      unfold twistedMap twistedMapOf combineMap
      simp only [LinearEquiv.apply_symm_apply]
      have hinv : (Equiv.ofBijective (fun x' ↦ S.T x' y) (S.T_bijective y)).symm (S.T c'.1 y) =
          c'.1 := (Equiv.ofBijective (fun x' ↦ S.T x' y) (S.T_bijective y)).symm_apply_apply c'.1
      rw [hinv, hyU]
    rw [hG]
    simp [c']
  · intro hpub
    set z' := splitVecEquiv K htn (S.A₂ z)
    have hGeq : S.twistedMap (S.A₂ z) = S.A₁.symm c := by
      apply S.A₁.injective
      simpa [publicMap] using hpub
    have hsplit : splitVecEquiv K htm (S.twistedMap (S.A₂ z)) = c' := by
      rw [hGeq]
    have hTw : splitVecEquiv K htm (S.twistedMap (S.A₂ z)) =
        ((Equiv.ofBijective (fun x' ↦ S.T x' z'.2) (S.T_bijective z'.2)).symm z'.1,
         S.U ((Equiv.ofBijective (fun x' ↦ S.T x' z'.2) (S.T_bijective z'.2)).symm z'.1) z'.2) := by
      unfold twistedMap twistedMapOf combineMap
      simp [z']
    rw [hTw] at hsplit
    have hc1 : (Equiv.ofBijective (fun x' ↦ S.T x' z'.2) (S.T_bijective z'.2)).symm z'.1 = c'.1 :=
      congrArg Prod.fst hsplit
    have hc2 : S.U c'.1 z'.2 = c'.2 := by
      have h := congrArg Prod.snd hsplit
      rwa [hc1] at h
    refine ⟨z'.2, hc2, ?_⟩
    have hx : S.T c'.1 z'.2 = z'.1 := by
      rw [← hc1]
      exact (Equiv.ofBijective (fun x' ↦ S.T x' z'.2) (S.T_bijective z'.2)).apply_symm_apply z'.1
    rw [hx]
    have hz' : (splitVecEquiv K htn).symm (z'.1, z'.2) = S.A₂ z := by
      simp [z']
    rw [hz', AffineEquiv.symm_apply_apply]

/-- Every plaintext `z` is recovered in the decryption set of its ciphertext `G_pub z`. -/
theorem self_mem_decryptSet (S : GenericCCZScheme K n m t htn htm) (z : Fin n → K) :
    z ∈ S.decryptSet (S.publicMap z) :=
  (S.mem_decryptSet_iff (S.publicMap z) z).mpr rfl

/-- The cardinality of the decryption set `G_pub⁻¹(c)` equals the number of solutions `y` to
`U(c'_T, y) = c'_U`. -/
theorem card_decryptSet_eq (S : GenericCCZScheme K n m t htn htm) (c : Fin m → K) :
    let c' := splitVecEquiv K htm (S.A₁.symm c)
    Nat.card (S.decryptSet c) = Nat.card { y : Fin (n - t) → K // S.U c'.1 y = c'.2 } := by
  intro c'
  refine Nat.card_congr
    { toFun := fun ⟨z, hz⟩ ↦
        ⟨(splitVecEquiv K htn (S.A₂ z)).2, by
          rcases hz with ⟨y, hyU, rfl⟩
          simpa using hyU⟩
      invFun := fun ⟨y, hyU⟩ ↦
        ⟨S.A₂.symm ((splitVecEquiv K htn).symm (S.T c'.1 y, y)), ⟨y, hyU, rfl⟩⟩
      left_inv := fun ⟨z, hz⟩ ↦ by
        rcases hz with ⟨y, hyU, rfl⟩
        apply Subtype.ext
        simp [c']
      right_inv := fun ⟨y, hyU⟩ ↦ by
        apply Subtype.ext
        simp }

/-- Section 3.1 (Signature): Produce a signature for message digest `w ∈ K^m` given a preimage `y`
satisfying `U(w_T, y) = w_U`. -/
def signFromPreimage (S : GenericCCZScheme K n m t htn htm) (w : Fin m → K)
    (y : Fin (n - t) → K) : Fin n → K :=
  let w' := splitVecEquiv K htm (S.A₁.symm w)
  S.A₂.symm ((splitVecEquiv K htn).symm (S.T w'.1 y, y))

/-- Section 3.1 (Signature verification correctness): If `y` solves `U(w_T, y) = w_U`, then
`G_pub (signFromPreimage w y) = w`. -/
theorem verifySignature_signFromPreimage (S : GenericCCZScheme K n m t htn htm)
    (w : Fin m → K) (y : Fin (n - t) → K)
    (hy : S.U (splitVecEquiv K htm (S.A₁.symm w)).1 y =
      (splitVecEquiv K htm (S.A₁.symm w)).2) :
    S.publicMap (S.signFromPreimage w y) = w :=
  (S.mem_decryptSet_iff w (S.signFromPreimage w y)).mp ⟨y, hy, rfl⟩

/-- Section 3.1 (Condition for signature scheme): Every hash `w ∈ K^m` admits a valid signature
if and only if `U(a, y) = b` has a solution `y ∈ K^{n-t}` for every `(a, b) ∈ K^t × K^{m-t}`. -/
theorem surjective_publicMap_iff (S : GenericCCZScheme K n m t htn htm) :
    Function.Surjective S.publicMap ↔
      ∀ (a : Fin t → K) (b : Fin (m - t) → K), ∃ y : Fin (n - t) → K, S.U a y = b := by
  constructor
  · intro hsurj a b
    let w := S.A₁ ((splitVecEquiv K htm).symm (a, b))
    obtain ⟨z, hz⟩ := hsurj w
    have hmem : z ∈ S.decryptSet w := (S.mem_decryptSet_iff w z).mpr hz
    rcases hmem with ⟨y, hyU, -⟩
    have hw' : splitVecEquiv K htm (S.A₁.symm w) = (a, b) := by
      simp [w]
    rw [hw'] at hyU
    exact ⟨y, hyU⟩
  · intro hU w
    set w' := splitVecEquiv K htm (S.A₁.symm w)
    obtain ⟨y, hy⟩ := hU w'.1 w'.2
    exact ⟨S.signFromPreimage w y, S.verifySignature_signFromPreimage w y hy⟩

end GenericCCZScheme

/-- Section 3.2.1 Remark: Without loss of generality in `T(x, y) = ℓ(x) + q(y)`, we may set
`ℓ = id`, absorbing `L(x, y) = (ℓ(x), y)` into `A₂' = L⁻¹ ∘ A₂` and replacing `q` by `ℓ⁻¹ ∘ q`. -/
theorem publicMap_wlog_identity_linear {K : Type*} [Field K] {n m t : ℕ}
    (htn : t ≤ n) (htm : t ≤ m)
    (ℓ : (Fin t → K) ≃ₗ[K] (Fin t → K))
    (q : (Fin (n - t) → K) → (Fin t → K))
    (U : (Fin t → K) → (Fin (n - t) → K) → (Fin (m - t) → K))
    (A₁ : (Fin m → K) ≃ᵃ[K] (Fin m → K))
    (A₂ : (Fin n → K) ≃ᵃ[K] (Fin n → K)) :
    let S : GenericCCZScheme K n m t htn htm :=
      ⟨fun x y ↦ ℓ x + q y, U, quadTwist_bijective ℓ q, A₁, A₂⟩
    let L_split : ((Fin t → K) × (Fin (n - t) → K)) ≃ₗ[K] ((Fin t → K) × (Fin (n - t) → K)) :=
      LinearEquiv.prodCongr ℓ (LinearEquiv.refl K _)
    let L : (Fin n → K) ≃ᵃ[K] (Fin n → K) :=
      (splitVecEquiv K htn).toAffineEquiv.trans
        (L_split.toAffineEquiv.trans (splitVecEquiv K htn).symm.toAffineEquiv)
    let S' : GenericCCZScheme K n m t htn htm :=
      ⟨fun x y ↦ x + ℓ.symm (q y), U, quadTwist_bijective (LinearEquiv.refl K _) (ℓ.symm ∘ q),
       A₁, A₂.trans L.symm⟩
    S.publicMap = S'.publicMap := by
  intro S L_split L S'
  ext z i
  simp only [GenericCCZScheme.publicMap, Function.comp_apply]
  suffices htw : S.twistedMap (S.A₂ z) = S'.twistedMap (S'.A₂ z) by
    change A₁ (S.twistedMap (S.A₂ z)) i = A₁ (S'.twistedMap (S'.A₂ z)) i
    rw [htw]
  set p := splitVecEquiv K htn (A₂ z)
  have hL : splitVecEquiv K htn (L.symm (A₂ z)) = (ℓ.symm p.1, p.2) := by
    have hinv : L ((splitVecEquiv K htn).symm (ℓ.symm p.1, p.2)) = A₂ z := by
      simp [L, L_split, p]
    have hsym : L.symm (A₂ z) = (splitVecEquiv K htn).symm (ℓ.symm p.1, p.2) :=
      (L.symm_apply_eq).mpr hinv.symm
    rw [hsym, LinearEquiv.apply_symm_apply]
  have h1 : S.twistedMap (A₂ z) =
      (splitVecEquiv K htm).symm (ℓ.symm p.1 - ℓ.symm (q p.2),
        U (ℓ.symm p.1 - ℓ.symm (q p.2)) p.2) := by
    unfold GenericCCZScheme.twistedMap twistedMapOf combineMap
    dsimp only [S]
    rw [quadTwist_symm_apply ℓ q p.1 p.2]
  have h2 : S'.twistedMap (L.symm (A₂ z)) =
      (splitVecEquiv K htm).symm (ℓ.symm p.1 - ℓ.symm (q p.2),
        U (ℓ.symm p.1 - ℓ.symm (q p.2)) p.2) := by
    unfold GenericCCZScheme.twistedMap twistedMapOf combineMap
    dsimp only [S']
    rw [hL]
    have hsym := quadTwist_symm_apply (LinearEquiv.refl K (Fin t → K)) (ℓ.symm ∘ q) (ℓ.symm p.1) p.2
    simp only [LinearEquiv.refl_symm, LinearEquiv.refl_apply, Function.comp_apply] at hsym
    rw [hsym]
  change S.twistedMap (A₂ z) = S'.twistedMap (L.symm (A₂ z))
  rw [h1, h2]

end GenericScheme

end Papers.arxiv_2405_20968
