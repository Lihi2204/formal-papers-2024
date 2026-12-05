module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Balasubramanian, Krishna Kaipa,
   Himanshi Khurana, "On the cardinality of matrices with prescribed rank and partial trace over
   a finite field", arXiv:2407.14273v2, https://arxiv.org/abs/2407.14273v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Papers.arxiv_2407_14273.Basic

import Papers.arxiv_2407_14273.Kravchuk

/-!
# Properties, Symmetry, and ${}_2\phi_2$ Representations (`arXiv:2407.14273`)

Formalization of the first part of Section 5 ("Some properties of $g_{m \times n, r, k}$") of
Balasubramanian, Kaipa, and Khurana (`arXiv:2407.14273`,
`cardinality.tex`, lines 661–740):
hyperplane sums and zero-sum identities, the normalized equidistribution measure
$h_{m \times n, r, k}$, Delsarte's $(r, k)$-symmetry (`\label{h_symmetry}`,
`\eqref{eq:hmnrk_symmetric}`), and Delsarte's ${}_2\phi_2$ hypergeometric representations.

## Main declarations

- Hyperplane sums and zero-sum: `Matrix.natCard_trace_mul_eq`, `Matrix.sum_natCard_traceLevelSet`,
  `Matrix.sum_partialTraceCard`, `Matrix.sum_traceDiff_eq_zero`,
  `Matrix.traceDiffPoly_eval_one_eq_zero`.
- Normalized trace difference: `Matrix.normTraceDiff`, `Matrix.normTraceDiff_def`,
  `Matrix.normTraceDiff_comm`, `Matrix.normTraceDiff_zero_rank`, `Matrix.normTraceDiff_zero_k`,
  `Matrix.normTraceDiffOfNat`, `Matrix.normTraceDiffOfNat_def`, `Matrix.normTraceDiffOfNat_comm`,
  `Matrix.normTraceDiffOfNat_zero_rank`, `Matrix.normTraceDiff_eq_normTraceDiffOfNat`.
- Delsarte symmetry and ${}_2\phi_2$ representations: `Matrix.normTraceDiffSymmSum`,
  `Matrix.normTraceDiffSymmSum_def`, `Matrix.normTraceDiffSymmSum_comm_rk`,
  `Matrix.normTraceDiffOfNat_eq_symmSum`, `Matrix.normTraceDiff_eq_symmSum`,
  `Matrix.normTraceDiff_eq_symmSum_of_le`, `Matrix.normTraceDiffOfNat_symm`,
  `Matrix.normTraceDiff_symm`, `Matrix.delsartePhi22`, `Matrix.delsartePhi22_def`,
  `Matrix.delsartePhi22_comm_rk`, `Matrix.delsartePhi22_eq_sum_range`,
  `Matrix.normTraceDiffOfNat_eq_sum_rankCount_div`, `Matrix.normTraceDiff_eq_sum_rankCount_div`,
  `Matrix.normTraceDiff_eq_tsum_rankCount_div`, `Matrix.normTraceDiffOfNat_eq_delsartePhi22`,
  `Matrix.normTraceDiff_eq_delsartePhi22`, `Matrix.normTraceDiff_two_three_two_one_zmod_two`.

## Source correspondence

- `cardinality.tex`, Section 5 (lines 661–740):
  - Hyperplane cardinality and zero-sum (lines 663–668): `Matrix.natCard_trace_mul_eq`,
    `Matrix.sum_natCard_traceLevelSet`, `Matrix.sum_partialTraceCard`,
    `Matrix.sum_traceDiff_eq_zero`, `Matrix.traceDiffPoly_eval_one_eq_zero`.
  - Equidistribution ratio $h_{m \times n, r, k}$ (lines 670–673): `Matrix.normTraceDiff`,
    `Matrix.normTraceDiffOfNat`.
  - Delsarte ${}_2\phi_2$ remark (lines 688–698): `Matrix.delsartePhi22`,
    `Matrix.normTraceDiff_eq_delsartePhi22`, `Matrix.normTraceDiff_eq_sum_rankCount_div`,
    `Matrix.normTraceDiff_eq_tsum_rankCount_div`.
  - Lemma `\label{h_symmetry}` and `\eqref{eq:hmnrk_symmetric}` (lines 683–686, 701–740):
    `Matrix.normTraceDiffSymmSum`, `Matrix.normTraceDiff_eq_symmSum`,
    `Matrix.normTraceDiff_eq_symmSum_of_le`, `Matrix.normTraceDiff_symm`,
    `Matrix.normTraceDiffOfNat_symm`.

-/

@[expose] public section

namespace Papers.arxiv_2407_14273

open Matrix

section HyperplaneSum

/-- For any nonzero $n \times m$ matrix $A$ over a finite field $F$ and any $\alpha \in F$, the
affine hyperplane $\{ X \in M_{m \times n}(F) \mid \mathrm{Tr}(A X) = \alpha \}$ has cardinality
$|F|^{mn - 1}$. -/
theorem natCard_trace_mul_eq {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) F) (hA : A ≠ 0) (α : F) :
    Nat.card { X : Matrix (Fin m) (Fin n) F // (A * X).trace = α } =
      Fintype.card F ^ (m * n - 1) := by
  classical
  have hex : ∃ p : Fin n × Fin m, A p.1 p.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (Matrix.ext fun i j ↦ h (i, j))
  obtain ⟨⟨i₀, j₀⟩, hij⟩ := hex
  let upd : Matrix (Fin m) (Fin n) F → F → Matrix (Fin m) (Fin n) F :=
    fun X c ↦ Matrix.of fun j i ↦ if j = j₀ ∧ i = i₀ then c else X j i
  have hupd_apply : ∀ X c j i, upd X c j i = if j = j₀ ∧ i = i₀ then c else X j i :=
    fun _ _ _ _ ↦ rfl
  have htr_upd : ∀ (X : Matrix (Fin m) (Fin n) F) (c : F),
      (A * upd X c).trace = (A * upd X 0).trace + A i₀ j₀ * c := fun X c ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hupd_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin m,
          A i j * (if j = j₀ ∧ i = i₀ then c else X j i) =
        ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin m,
          A i j * (if j = j₀ ∧ i = i₀ then 0 else X j i) := by
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ite_eq_right (fun h ↦ Finset.ne_of_mem_erase hi h.2),
        ite_eq_right (fun h ↦ Finset.ne_of_mem_erase hi h.2)]
    rw [hrest, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hrestj : ∑ j ∈ Finset.univ.erase j₀,
          A i₀ j * (if j = j₀ ∧ i₀ = i₀ then c else X j i₀) =
        ∑ j ∈ Finset.univ.erase j₀,
          A i₀ j * (if j = j₀ ∧ i₀ = i₀ then 0 else X j i₀) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right (fun h ↦ Finset.ne_of_mem_erase hj h.1),
        ite_eq_right (fun h ↦ Finset.ne_of_mem_erase hj h.1)]
    rw [hrestj]; simp only [and_self, ↓reduceIte, mul_zero]; ring
  let e₁ : { X : Matrix (Fin m) (Fin n) F // (A * X).trace = α } ≃
      { Y : Matrix (Fin m) (Fin n) F // Y j₀ i₀ = 0 } :=
    { toFun := fun X ↦ ⟨upd X.1 0, by simp [upd]⟩
      invFun := fun Y ↦ ⟨upd Y.1 ((α - (A * Y.1).trace) * (A i₀ j₀)⁻¹), by
        have hy : upd Y.1 0 = Y.1 := by
          ext j i; rw [hupd_apply]; split_ifs with h
          · rcases h with ⟨rfl, rfl⟩; exact Y.2.symm
          · rfl
        rw [htr_upd Y.1, hy, mul_comm (α - (A * Y.1).trace), ← mul_assoc,
          mul_inv_cancel₀ hij, one_mul, add_sub_cancel]⟩
      left_inv := fun X ↦ Subtype.ext (by
        ext j i; dsimp; rw [hupd_apply, hupd_apply]; split_ifs with h
        · have hx : upd X.1 (X.1 j₀ i₀) = X.1 := by
            ext a b; rw [hupd_apply]; split_ifs with hab
            · rw [hab.1, hab.2]
            · rfl
          have htr := htr_upd X.1 (X.1 j₀ i₀)
          rw [hx, X.2] at htr
          rw [h.1, h.2,
            show α - (A * upd X.1 0).trace = A i₀ j₀ * X.1 j₀ i₀ from
              sub_eq_of_eq_add' htr,
            mul_comm (A i₀ j₀), mul_assoc, mul_inv_cancel₀ hij, mul_one]
        · rfl)
      right_inv := fun Y ↦ Subtype.ext (by
        ext j i; dsimp; rw [hupd_apply, hupd_apply]; split_ifs with h
        · rw [h.1, h.2, Y.2]
        · rfl) }
  let e₂ : { Y : Matrix (Fin m) (Fin n) F // Y j₀ i₀ = 0 } ≃
      ({ p : Fin m × Fin n // p ≠ (j₀, i₀) } → F) :=
    { toFun := fun Y p ↦ Y.1 p.1.1 p.1.2
      invFun := fun f ↦ ⟨Matrix.of fun j i ↦ if h : (j, i) = (j₀, i₀) then 0 else f ⟨(j, i), h⟩,
        by simp⟩
      left_inv := fun Y ↦ Subtype.ext (by
        ext j i; dsimp; split_ifs with h
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; exact Y.2.symm
        · rfl)
      right_inv := fun f ↦ funext fun p ↦ dite_eq_right fun h ↦ absurd h p.2 }
  rw [Nat.card_congr (e₁.trans e₂), Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- Partitioning the affine hyperplane $\{ X \mid \mathrm{Tr}(A X) = \alpha \}$ by rank gives
$\sum_{r=0}^{\min(m, n)} |Z^{\alpha}_{A, r}| = |F|^{mn - 1}$ when $A \ne 0$. -/
theorem sum_natCard_traceLevelSet {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) F) (hA : A ≠ 0) (α : F) :
    ∑ r ∈ Finset.range (min m n + 1), Nat.card (traceLevelSet A r α) =
      Fintype.card F ^ (m * n - 1) := by
  rw [← natCard_trace_mul_eq A hA α, ← Nat.card_congr (Equiv.sigmaFiberEquiv
    (fun X : { X : Matrix (Fin m) (Fin n) F // (A * X).trace = α } ↦
      (⟨X.1.rank, Nat.lt_succ_iff.mpr (le_min X.1.rank_le_height X.1.rank_le_width)⟩ :
        Fin (min m n + 1)))), Nat.card_sigma, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ Nat.card_congr
    ({ toFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, Fin.ext x.2.1⟩
       invFun := fun x ↦ ⟨x.1.1, congrArg Fin.val x.2, x.1.2⟩
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl } :
      traceLevelSet A r.1 α ≃
        { X : { X : Matrix (Fin m) (Fin n) F // (A * X).trace = α } //
          (⟨X.1.rank, Nat.lt_succ_iff.mpr (le_min X.1.rank_le_height X.1.rank_le_width)⟩ :
            Fin (min m n + 1)) = r })

/-- Summing `Matrix.partialTraceCard F m n r k α` over $0 \le r \le \min(m, n)$ gives
$|F|^{mn - 1}$ whenever $0 < k$ and $k \le m, n$. -/
theorem sum_partialTraceCard {F : Type*} [Field F] [Fintype F] {m n k : ℕ}
    (hk : 0 < k) (hkm : k ≤ m) (hkn : k ≤ n) (α : F) :
    ∑ r ∈ Finset.range (min m n + 1), partialTraceCard F m n r k α =
      Fintype.card F ^ (m * n - 1) := by
  let A := rankNormalForm F n m k
  have hA : A ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin n) (Fin m) F ↦ M ⟨0, by omega⟩ ⟨0, by omega⟩) h0
    simp [A, rankNormalForm_apply, hk] at h00
  calc ∑ r ∈ Finset.range (min m n + 1), partialTraceCard F m n r k α
      = ∑ r ∈ Finset.range (min m n + 1), Nat.card (traceLevelSet A r α) :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [partialTraceCard_def]
            exact Nat.card_congr (partialTraceRankSetEquivTraceLevelSet F m n r k α)
    _ = Fintype.card F ^ (m * n - 1) := sum_natCard_traceLevelSet A hA α

/-- The signed trace differences sum to zero over all ranks when $0 < k$ and $k \le m, n$:
$\sum_{r=0}^{\min(m, n)} g_{m \times n, r, k} = 0$. -/
theorem sum_traceDiff_eq_zero {F : Type*} [Field F] [Finite F] {m n k : ℕ}
    (hk : 0 < k) (hkm : k ≤ m) (hkn : k ≤ n) :
    ∑ r ∈ Finset.range (min m n + 1), traceDiff F m n r k = 0 := by
  have := Fintype.ofFinite F
  rw [Finset.sum_congr rfl fun r _ ↦ traceDiff_def F m n r k, Finset.sum_sub_distrib,
    ← Nat.cast_sum, ← Nat.cast_sum, sum_partialTraceCard hk hkm hkn 0,
    sum_partialTraceCard hk hkm hkn 1, sub_self]

/-- Evaluating the generating polynomial `Matrix.traceDiffPoly F m n k` at $1$ gives $0$ when
$0 < k$ and $k \le m, n$. -/
theorem traceDiffPoly_eval_one_eq_zero {F : Type*} [Field F] [Finite F] {m n k : ℕ}
    (hk : 0 < k) (hkm : k ≤ m) (hkn : k ≤ n) :
    (traceDiffPoly F m n k).eval 1 = 0 := by
  rw [traceDiffPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one]
  exact sum_traceDiff_eq_zero hk hkm hkn

end HyperplaneSum

section NormalizedTraceDiff

/-- Normalized signed trace difference $h_{m \times n, r, k} = g_{m \times n, r, k} /
a(m \times n, r, |F|) \in \mathbb{Q}$. -/
noncomputable def normTraceDiff (F : Type*) [Field F] [Fintype F] (m n r k : ℕ) : ℚ :=
  (traceDiff F m n r k : ℚ) / (rankCount (Fintype.card F) m n r : ℚ)

/-- Definitional unfolding of `Matrix.normTraceDiff`. -/
theorem normTraceDiff_def (F : Type*) [Field F] [Fintype F] (m n r k : ℕ) :
    normTraceDiff F m n r k =
      (traceDiff F m n r k : ℚ) / (rankCount (Fintype.card F) m n r : ℚ) := rfl

/-- Symmetry of `Matrix.normTraceDiff` under transposing matrix dimensions. -/
theorem normTraceDiff_comm (F : Type*) [Field F] [Fintype F] (m n r k : ℕ) :
    normTraceDiff F m n r k = normTraceDiff F n m r k := by
  rw [normTraceDiff_def, normTraceDiff_def, traceDiff_comm, rankCount_comm]

/-- At rank $r = 0$, `Matrix.normTraceDiff F m n 0 k = 1`. -/
@[simp] theorem normTraceDiff_zero_rank (F : Type*) [Field F] [Fintype F] (m n k : ℕ) :
    normTraceDiff F m n 0 k = 1 := by
  simp [normTraceDiff_def]

/-- At $k = 0$ and $r \le \min(m, n)$, `Matrix.normTraceDiff F m n r 0 = 1`. -/
theorem normTraceDiff_zero_k {F : Type*} [Field F] [Fintype F] {m n r : ℕ}
    (hr : r ≤ min m n) : normTraceDiff F m n r 0 = 1 := by
  rw [normTraceDiff_def, traceDiff_zero_k, Int.cast_natCast]
  have hpos : (0 : ℚ) < (rankCount (Fintype.card F) m n r : ℚ) := by
    exact_mod_cast rankCount_pos Fintype.one_lt_card
      (hr.trans (min_le_left m n)) (hr.trans (min_le_right m n))
  exact div_self hpos.ne'

/-- Parameterized normalized trace difference $h_{m \times n, r, k}(q) = g_{m \times n, r, k}(q) /
a(m \times n, r, q) \in \mathbb{Q}$ in terms of `traceDiffFormula` and `rankCount`. -/
def normTraceDiffOfNat (q m n r k : ℕ) : ℚ :=
  (traceDiffFormula q m n r k : ℚ) / (rankCount q m n r : ℚ)

/-- Definitional unfolding of `Matrix.normTraceDiffOfNat`. -/
theorem normTraceDiffOfNat_def (q m n r k : ℕ) :
    normTraceDiffOfNat q m n r k = (traceDiffFormula q m n r k : ℚ) / (rankCount q m n r : ℚ) :=
  rfl

/-- Symmetry of `Matrix.normTraceDiffOfNat` under swapping $m$ and $n$. -/
theorem normTraceDiffOfNat_comm (q m n r k : ℕ) :
    normTraceDiffOfNat q m n r k = normTraceDiffOfNat q n m r k := by
  rw [normTraceDiffOfNat_def, normTraceDiffOfNat_def, traceDiffFormula_comm, rankCount_comm]

/-- At rank $r = 0$, `Matrix.normTraceDiffOfNat q m n 0 k = 1`. -/
@[simp] theorem normTraceDiffOfNat_zero_rank (q m n k : ℕ) :
    normTraceDiffOfNat q m n 0 k = 1 := by
  rw [normTraceDiffOfNat_def, traceDiffFormula_def]; simp

/-- Over a finite field $F$, `Matrix.normTraceDiff F m n r k` equals
`Matrix.normTraceDiffOfNat |F| m n r k` when $k \le m, n$. -/
theorem normTraceDiff_eq_normTraceDiffOfNat {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hkm : k ≤ m) (hkn : k ≤ n) :
    normTraceDiff F m n r k = normTraceDiffOfNat (Fintype.card F) m n r k := by
  rw [normTraceDiff_def, normTraceDiffOfNat_def, traceDiff_eq_traceDiffFormula hkm hkn]

end NormalizedTraceDiff

section DelsarteSymmetryAndPhi22

private lemma choose_two_add_sub {i a : ℕ} (hi : i ≤ a) :
    i.choose 2 + (a - i).choose 2 + i * (a - i) = a.choose 2 := by
  have h2 : ∀ n : ℕ, 2 * n.choose 2 + n = n * n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  have := h2 i; have := h2 d; have := h2 (i + d)
  rw [Nat.add_sub_cancel_left]; nlinarith

private lemma qPochhammer_pow_ne_zero {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {q : K} (hq : 1 < q) {c : ℕ} (hc : 1 ≤ c) (d : ℕ) :
    TauCeti.qPochhammer (q ^ c) q d ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro t _ h1
  rw [← pow_add] at h1
  exact (one_lt_pow₀ hq (by omega : c + t ≠ 0)).ne' h1

private lemma prod_pow_sub_pow_eq_qPochhammer {R : Type*} [CommRing R] (q : R) {a b : ℕ}
    (hab : b ≤ a) :
    (∏ t ∈ Finset.range b, (q ^ a - q ^ t)) =
      (-1 : R) ^ b * q ^ (b.choose 2) * TauCeti.qPochhammer (q ^ (a - b + 1)) q b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hqpow : q ^ (a - (b + 1) + 1) * q = q ^ (a - b + 1) := by
      rw [← pow_succ]; congr 1; omega
    have hch : (b + 1).choose 2 = b.choose 2 + b := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hq : (-1 : R) * q ^ b * (1 - q ^ (a - (b + 1) + 1)) = q ^ a - q ^ b := by
      calc (-1 : R) * q ^ b * (1 - q ^ (a - (b + 1) + 1))
          = q ^ b * q ^ (a - (b + 1) + 1) - q ^ b := by ring
        _ = q ^ (b + (a - (b + 1) + 1)) - q ^ b := by rw [← pow_add]
        _ = q ^ a - q ^ b := by rw [show b + (a - (b + 1) + 1) = a by omega]
    rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hab), TauCeti.qPochhammer_succ_left, hqpow,
      hch, pow_succ (-1 : R) b, pow_add q (b.choose 2) b]
    calc (-1 : R) ^ b * q ^ (b.choose 2) * TauCeti.qPochhammer (q ^ (a - b + 1)) q b *
          (q ^ a - q ^ b)
        = ((-1 : R) * q ^ b * (1 - q ^ (a - (b + 1) + 1))) *
            ((-1 : R) ^ b * q ^ (b.choose 2) * TauCeti.qPochhammer (q ^ (a - b + 1)) q b) := by
          rw [hq, mul_comm]
      _ = (-1 : R) ^ b * -1 * (q ^ (b.choose 2) * q ^ b) *
            ((1 - q ^ (a - (b + 1) + 1)) * TauCeti.qPochhammer (q ^ (a - b + 1)) q b) := by
          ring

private lemma prod_pow_sub_pow_rat_eq {q : ℕ} (hq : 1 ≤ q) {a b : ℕ} (hab : b ≤ a) :
    ((∏ t ∈ Finset.range b, (q ^ a - q ^ t) : ℕ) : ℚ) =
      (-1 : ℚ) ^ b * (q : ℚ) ^ (b.choose 2) *
        TauCeti.qPochhammer ((q : ℚ) ^ (a - b + 1)) (q : ℚ) b := by
  have hcast : ((∏ t ∈ Finset.range b, (q ^ a - q ^ t) : ℕ) : ℚ) =
      ∏ t ∈ Finset.range b, ((q : ℚ) ^ a - (q : ℚ) ^ t) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    have hta : t ≤ a := (Finset.mem_range.mp ht).le.trans hab
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq hta), Nat.cast_pow, Nat.cast_pow]
  rw [hcast, prod_pow_sub_pow_eq_qPochhammer (q : ℚ) hab]

private lemma cardGL_rat_eq_qPochhammer {q : ℕ} (hq : 1 ≤ q) (b : ℕ) :
    (cardGL q b : ℚ) = (-1 : ℚ) ^ b * (q : ℚ) ^ (b.choose 2) *
      TauCeti.qPochhammer (q : ℚ) (q : ℚ) b := by
  rw [cardGL_def]
  simpa only [Nat.sub_self, zero_add, pow_one] using prod_pow_sub_pow_rat_eq hq (a := b) le_rfl

private lemma qBinom_rat_eq_qPochhammer_div {q : ℕ} (hq : 2 ≤ q) {a b : ℕ} (hab : b ≤ a) :
    qBinom (q : ℚ) a b = TauCeti.qPochhammer ((q : ℚ) ^ (a - b + 1)) (q : ℚ) b /
      TauCeti.qPochhammer (q : ℚ) (q : ℚ) b := by
  have hq1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
  have hden : TauCeti.qPochhammer (q : ℚ) (q : ℚ) b ≠ 0 := by
    simpa only [pow_one] using qPochhammer_pow_ne_zero hq1 (c := 1) le_rfl b
  have hmul := congrArg (Nat.cast : ℕ → ℚ) (qBinom_mul_cardGL q a b)
  have hqb : ((qBinom q a b : ℕ) : ℚ) = qBinom (q : ℚ) a b := by
    simpa only [Nat.coe_castRingHom] using RingHom.map_qBinom (Nat.castRingHom ℚ) q a b
  rw [Nat.cast_mul, hqb, cardGL_rat_eq_qPochhammer (by omega) b,
    prod_pow_sub_pow_rat_eq (by omega) hab] at hmul
  rw [eq_div_iff hden]
  have hpow_ne : (-1 : ℚ) ^ b * (q : ℚ) ^ (b.choose 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by positivity))
  exact mul_left_cancel₀ hpow_ne (by linear_combination hmul)

private lemma rankCount_rat_eq_qPochhammer_div {q : ℕ} (hq : 2 ≤ q) {a b s : ℕ}
    (ha : s ≤ a) (hb : s ≤ b) :
    (rankCount q a b s : ℚ) = (-1 : ℚ) ^ s * (q : ℚ) ^ (s.choose 2) *
      TauCeti.qPochhammer ((q : ℚ) ^ (a - s + 1)) (q : ℚ) s *
      TauCeti.qPochhammer ((q : ℚ) ^ (b - s + 1)) (q : ℚ) s /
      TauCeti.qPochhammer (q : ℚ) (q : ℚ) s := by
  have hq1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
  have hden : TauCeti.qPochhammer (q : ℚ) (q : ℚ) s ≠ 0 := by
    simpa only [pow_one] using qPochhammer_pow_ne_zero hq1 (c := 1) le_rfl s
  have hrc : (rankCount q a b s : ℚ) =
      qBinom (q : ℚ) a s * qBinom (q : ℚ) b s * (cardGL q s : ℚ) := by
    rw [rankCount_def]
    have hqa : ((qBinom q a s : ℕ) : ℚ) = qBinom (q : ℚ) a s := by
      simpa only [Nat.coe_castRingHom] using RingHom.map_qBinom (Nat.castRingHom ℚ) q a s
    have hqb : ((qBinom q b s : ℕ) : ℚ) = qBinom (q : ℚ) b s := by
      simpa only [Nat.coe_castRingHom] using RingHom.map_qBinom (Nat.castRingHom ℚ) q b s
    rw [Nat.cast_mul, Nat.cast_mul, hqa, hqb]
  rw [hrc, qBinom_rat_eq_qPochhammer_div hq ha, qBinom_rat_eq_qPochhammer_div hq hb,
    cardGL_rat_eq_qPochhammer (by omega) s]
  field_simp

/-- Symmetric $q$-Pochhammer sum for $h_{m \times n, r, k}$, summed over
$r + k - \min(m, n) \le i \le \min(r, k)$. -/
def normTraceDiffSymmSum (q : ℚ) (m n r k : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc (r + k - min m n) (min r k),
    (q ^ ((k - i) * (r - i)) / TauCeti.qPochhammer q q i *
      TauCeti.qPochhammer (q ^ (k - i + 1)) q i *
      TauCeti.qPochhammer (q ^ (r - i + 1)) q i *
      TauCeti.qPochhammer (q ^ (m + 1 + i - r - k)) q (r + k - i) *
      TauCeti.qPochhammer (q ^ (n + 1 + i - r - k)) q (r + k - i)) /
    (TauCeti.qPochhammer (q ^ (m - r + 1)) q r *
      TauCeti.qPochhammer (q ^ (m - k + 1)) q k *
      TauCeti.qPochhammer (q ^ (n - r + 1)) q r *
      TauCeti.qPochhammer (q ^ (n - k + 1)) q k)

/-- Definitional unfolding of `Matrix.normTraceDiffSymmSum`. -/
theorem normTraceDiffSymmSum_def (q : ℚ) (m n r k : ℕ) :
    normTraceDiffSymmSum q m n r k =
      ∑ i ∈ Finset.Icc (r + k - min m n) (min r k),
        (q ^ ((k - i) * (r - i)) / TauCeti.qPochhammer q q i *
          TauCeti.qPochhammer (q ^ (k - i + 1)) q i *
          TauCeti.qPochhammer (q ^ (r - i + 1)) q i *
          TauCeti.qPochhammer (q ^ (m + 1 + i - r - k)) q (r + k - i) *
          TauCeti.qPochhammer (q ^ (n + 1 + i - r - k)) q (r + k - i)) /
        (TauCeti.qPochhammer (q ^ (m - r + 1)) q r *
          TauCeti.qPochhammer (q ^ (m - k + 1)) q k *
          TauCeti.qPochhammer (q ^ (n - r + 1)) q r *
          TauCeti.qPochhammer (q ^ (n - k + 1)) q k) := rfl

/-- Symmetry of `Matrix.normTraceDiffSymmSum` under swapping $r$ and $k$. -/
theorem normTraceDiffSymmSum_comm_rk (q : ℚ) (m n r k : ℕ) :
    normTraceDiffSymmSum q m n r k = normTraceDiffSymmSum q m n k r := by
  rw [normTraceDiffSymmSum_def, normTraceDiffSymmSum_def, add_comm r k, min_comm r k]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show m + 1 + i - k - r = m + 1 + i - r - k by omega,
    show n + 1 + i - k - r = n + 1 + i - r - k by omega]
  ring

/-- Equality of `Matrix.normTraceDiffOfNat` and `Matrix.normTraceDiffSymmSum` for $q \ge 2$ and
$r, k \le \min(m, n)$. -/
theorem normTraceDiffOfNat_eq_symmSum {q m n r k : ℕ} (hq : 2 ≤ q) (hr : r ≤ min m n)
    (hk : k ≤ min m n) :
    normTraceDiffOfNat q m n r k = normTraceDiffSymmSum (q : ℚ) m n r k := by
  have hkm : k ≤ m := hk.trans (min_le_left m n)
  have hkn : k ≤ n := hk.trans (min_le_right m n)
  have hrm : r ≤ m := hr.trans (min_le_left m n)
  have hrn : r ≤ n := hr.trans (min_le_right m n)
  have hq1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
  rw [normTraceDiffOfNat_def, traceDiffFormula_eq_sum_Icc (le_min hkm hkn), Int.cast_sum,
    Finset.sum_div, normTraceDiffSymmSum_def, add_comm k r]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hir : i ≤ r := hi.2.trans (min_le_left r k)
  have hik : i ≤ k := hi.2.trans (min_le_right r k)
  have hmri : r - i ≤ m - k := by omega
  have hnri : r - i ≤ n - k := by omega
  have hqb : ((qBinom (q : ℤ) k i : ℤ) : ℚ) = qBinom (q : ℚ) k i := by
    simpa using RingHom.map_qBinom (Int.castRingHom ℚ) (q : ℤ) k i
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, hqb]
  rw [qBinom_rat_eq_qPochhammer_div hq hik, rankCount_rat_eq_qPochhammer_div hq hmri hnri,
    rankCount_rat_eq_qPochhammer_div hq hrm hrn]
  have hp_r : TauCeti.qPochhammer (q : ℚ) (q : ℚ) r =
      TauCeti.qPochhammer (q : ℚ) (q : ℚ) (r - i) *
        TauCeti.qPochhammer ((q : ℚ) ^ (r - i + 1)) (q : ℚ) i := by
    conv_lhs => rw [show r = (r - i) + i by omega, TauCeti.qPochhammer_add]
    rw [show (q : ℚ) * (q : ℚ) ^ (r - i) = (q : ℚ) ^ (r - i + 1) by rw [pow_succ']]
  have hp_m : TauCeti.qPochhammer ((q : ℚ) ^ (m + 1 + i - r - k)) (q : ℚ) (r + k - i) =
      TauCeti.qPochhammer ((q : ℚ) ^ (m - k - (r - i) + 1)) (q : ℚ) (r - i) *
        TauCeti.qPochhammer ((q : ℚ) ^ (m - k + 1)) (q : ℚ) k := by
    rw [show m - k - (r - i) + 1 = m + 1 + i - r - k by omega,
      show r + k - i = (r - i) + k by omega, TauCeti.qPochhammer_add, ← pow_add,
      show m + 1 + i - r - k + (r - i) = m - k + 1 by omega]
  have hp_n : TauCeti.qPochhammer ((q : ℚ) ^ (n + 1 + i - r - k)) (q : ℚ) (r + k - i) =
      TauCeti.qPochhammer ((q : ℚ) ^ (n - k - (r - i) + 1)) (q : ℚ) (r - i) *
        TauCeti.qPochhammer ((q : ℚ) ^ (n - k + 1)) (q : ℚ) k := by
    rw [show n - k - (r - i) + 1 = n + 1 + i - r - k by omega,
      show r + k - i = (r - i) + k by omega, TauCeti.qPochhammer_add, ← pow_add,
      show n + 1 + i - r - k + (r - i) = n - k + 1 by omega]
  have hpmr : TauCeti.qPochhammer ((q : ℚ) ^ (m - r + 1)) (q : ℚ) r ≠ 0 :=
    qPochhammer_pow_ne_zero hq1 (by omega) r
  have hpmk : TauCeti.qPochhammer ((q : ℚ) ^ (m - k + 1)) (q : ℚ) k ≠ 0 :=
    qPochhammer_pow_ne_zero hq1 (by omega) k
  have hpnr : TauCeti.qPochhammer ((q : ℚ) ^ (n - r + 1)) (q : ℚ) r ≠ 0 :=
    qPochhammer_pow_ne_zero hq1 (by omega) r
  have hpnk : TauCeti.qPochhammer ((q : ℚ) ^ (n - k + 1)) (q : ℚ) k ≠ 0 :=
    qPochhammer_pow_ne_zero hq1 (by omega) k
  have hpi : TauCeti.qPochhammer (q : ℚ) (q : ℚ) i ≠ 0 := by
    simpa only [pow_one] using qPochhammer_pow_ne_zero hq1 (c := 1) le_rfl i
  have hpri : TauCeti.qPochhammer (q : ℚ) (q : ℚ) (r - i) ≠ 0 := by
    simpa only [pow_one] using qPochhammer_pow_ne_zero hq1 (c := 1) le_rfl (r - i)
  have hpr : TauCeti.qPochhammer (q : ℚ) (q : ℚ) r ≠ 0 := by
    simpa only [pow_one] using qPochhammer_pow_ne_zero hq1 (c := 1) le_rfl r
  have hsign : (-1 : ℚ) ^ i * (-1 : ℚ) ^ (r - i) = (-1 : ℚ) ^ r := by
    rw [← pow_add, show i + (r - i) = r by omega]
  have hexp : i.choose 2 + k * (r - i) + (r - i).choose 2 = r.choose 2 + (k - i) * (r - i) := by
    have hch := choose_two_add_sub hir
    rw [show k * (r - i) = (k - i) * (r - i) + i * (r - i) by
      rw [← Nat.add_mul, Nat.sub_add_cancel hik]]
    omega
  rw [hp_m, hp_n, hp_r]
  have hqpow1 : (q : ℚ) ^ (i.choose 2 + k * (r - i)) * (q : ℚ) ^ ((r - i).choose 2) =
      (q : ℚ) ^ (r.choose 2) * (q : ℚ) ^ ((k - i) * (r - i)) := by
    rw [← pow_add, ← pow_add, hexp]
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hneg_ne : (-1 : ℚ) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
  have hqr_ne : (q : ℚ) ^ (r.choose 2) ≠ 0 := pow_ne_zero _ hq0
  field_simp
  have hcomb : (-1 : ℚ) ^ i * (q : ℚ) ^ (i.choose 2 + k * (r - i)) *
        (-1 : ℚ) ^ (r - i) * (q : ℚ) ^ ((r - i).choose 2) =
      (-1 : ℚ) ^ r * (q : ℚ) ^ (r.choose 2) * (q : ℚ) ^ ((k - i) * (r - i)) := by
    calc (-1 : ℚ) ^ i * (q : ℚ) ^ (i.choose 2 + k * (r - i)) *
          (-1 : ℚ) ^ (r - i) * (q : ℚ) ^ ((r - i).choose 2)
        = ((-1 : ℚ) ^ i * (-1 : ℚ) ^ (r - i)) *
            ((q : ℚ) ^ (i.choose 2 + k * (r - i)) * (q : ℚ) ^ ((r - i).choose 2)) := by ring
      _ = (-1 : ℚ) ^ r * ((q : ℚ) ^ (r.choose 2) * (q : ℚ) ^ ((k - i) * (r - i))) := by
            rw [hsign, hqpow1]
      _ = _ := by ring
  linear_combination
    (TauCeti.qPochhammer ((q : ℚ) ^ (k - i + 1)) (q : ℚ) i *
      TauCeti.qPochhammer ((q : ℚ) ^ (m - k - (r - i) + 1)) (q : ℚ) (r - i) *
      TauCeti.qPochhammer ((q : ℚ) ^ (n - k - (r - i) + 1)) (q : ℚ) (r - i) *
      TauCeti.qPochhammer ((q : ℚ) ^ (r - i + 1)) (q : ℚ) i) * hcomb

/-- Symmetric $q$-Pochhammer representation for `Matrix.normTraceDiff` when
$r, k \le \min(m, n)$. -/
theorem normTraceDiff_eq_symmSum {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hr : r ≤ min m n) (hk : k ≤ min m n) :
    normTraceDiff F m n r k = normTraceDiffSymmSum (Fintype.card F : ℚ) m n r k := by
  rw [normTraceDiff_eq_normTraceDiffOfNat (hk.trans (min_le_left _ _))
    (hk.trans (min_le_right _ _))]
  exact normTraceDiffOfNat_eq_symmSum Fintype.one_lt_card hr hk

/-- Symmetric $q$-Pochhammer formula for `Matrix.normTraceDiff` when $k \le m$, $r \le m$, and
$m \le n$, with explicit summation range $[r + k - m, \min(r, k)]$. -/
theorem normTraceDiff_eq_symmSum_of_le {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hkm : k ≤ m) (hrm : r ≤ m) (hmn : m ≤ n) :
    normTraceDiff F m n r k =
      ∑ i ∈ Finset.Icc (r + k - m) (min r k),
        ((Fintype.card F : ℚ) ^ ((k - i) * (r - i)) /
            TauCeti.qPochhammer (Fintype.card F : ℚ) (Fintype.card F : ℚ) i *
          TauCeti.qPochhammer ((Fintype.card F : ℚ) ^ (k - i + 1)) (Fintype.card F : ℚ) i *
          TauCeti.qPochhammer ((Fintype.card F : ℚ) ^ (r - i + 1)) (Fintype.card F : ℚ) i *
          TauCeti.qPochhammer ((Fintype.card F : ℚ) ^ (m + 1 + i - r - k))
            (Fintype.card F : ℚ) (r + k - i) *
          TauCeti.qPochhammer ((Fintype.card F : ℚ) ^ (n + 1 + i - r - k))
            (Fintype.card F : ℚ) (r + k - i)) /
        (TauCeti.qPochhammer ((Fintype.card F : ℚ) ^ (m - r + 1)) (Fintype.card F : ℚ) r *
          TauCeti.qPochhammer ((Fintype.card F : ℚ) ^ (m - k + 1)) (Fintype.card F : ℚ) k *
          TauCeti.qPochhammer ((Fintype.card F : ℚ) ^ (n - r + 1)) (Fintype.card F : ℚ) r *
          TauCeti.qPochhammer ((Fintype.card F : ℚ) ^ (n - k + 1)) (Fintype.card F : ℚ) k) := by
  have hr' : r ≤ min m n := le_min hrm (hrm.trans hmn)
  have hk' : k ≤ min m n := le_min hkm (hkm.trans hmn)
  simpa only [min_eq_left hmn] using
    (normTraceDiff_eq_symmSum (F := F) hr' hk').trans (normTraceDiffSymmSum_def _ _ _ _ _)

/-- **Delsarte Symmetry**: for $q \ge 2$ and $r, k \le \min(m, n)$,
`Matrix.normTraceDiffOfNat q m n r k = Matrix.normTraceDiffOfNat q m n k r`. -/
theorem normTraceDiffOfNat_symm {q m n r k : ℕ} (hq : 2 ≤ q) (hr : r ≤ min m n)
    (hk : k ≤ min m n) :
    normTraceDiffOfNat q m n r k = normTraceDiffOfNat q m n k r := by
  rw [normTraceDiffOfNat_eq_symmSum hq hr hk, normTraceDiffSymmSum_comm_rk,
    ← normTraceDiffOfNat_eq_symmSum hq hk hr]

/-- **Delsarte Symmetry**: for any finite field $F$ and $r, k \le \min(m, n)$,
$h_{m \times n, r, k} = h_{m \times n, k, r}$. -/
theorem normTraceDiff_symm {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hr : r ≤ min m n) (hk : k ≤ min m n) :
    normTraceDiff F m n r k = normTraceDiff F m n k r := by
  rw [normTraceDiff_eq_symmSum hr hk, normTraceDiffSymmSum_comm_rk,
    ← normTraceDiff_eq_symmSum hk hr]

/-- Delsarte's basic hypergeometric ${}_2\phi_2$ series:
${}_2\phi_2\bigl(\begin{smallmatrix} q^{-r}, q^{-k} \\ q^{-m}, q^{-n} \end{smallmatrix}; q; q\bigr)
= \sum_{j \ge 0} \frac{(q^{-r}; q)_j (q^{-k}; q)_j q^j}{(q^{-m}; q)_j (q^{-n}; q)_j (q; q)_j}$. -/
noncomputable def delsartePhi22 (q : ℚ) (r k m n : ℕ) : ℚ :=
  ∑' j : ℕ,
    (TauCeti.qPochhammer (q⁻¹ ^ r) q j * TauCeti.qPochhammer (q⁻¹ ^ k) q j * q ^ j) /
      (TauCeti.qPochhammer (q⁻¹ ^ m) q j * TauCeti.qPochhammer (q⁻¹ ^ n) q j *
        TauCeti.qPochhammer q q j)

/-- Definitional unfolding of `Matrix.delsartePhi22`. -/
theorem delsartePhi22_def (q : ℚ) (r k m n : ℕ) :
    delsartePhi22 q r k m n =
      ∑' j : ℕ,
        (TauCeti.qPochhammer (q⁻¹ ^ r) q j * TauCeti.qPochhammer (q⁻¹ ^ k) q j * q ^ j) /
          (TauCeti.qPochhammer (q⁻¹ ^ m) q j * TauCeti.qPochhammer (q⁻¹ ^ n) q j *
            TauCeti.qPochhammer q q j) := rfl

/-- Symmetry of `Matrix.delsartePhi22` in $r$ and $k$. -/
theorem delsartePhi22_comm_rk (q : ℚ) (r k m n : ℕ) :
    delsartePhi22 q r k m n = delsartePhi22 q k r m n := by
  rw [delsartePhi22_def, delsartePhi22_def]
  exact tsum_congr fun j ↦ by rw [mul_comm (TauCeti.qPochhammer (q⁻¹ ^ r) q j)]

/-- For $q \ne 0$, the ${}_2\phi_2$ series `Matrix.delsartePhi22` terminates at $j = \min(r, k)$. -/
theorem delsartePhi22_eq_sum_range {q : ℚ} (hq : q ≠ 0) (r k m n : ℕ) :
    delsartePhi22 q r k m n =
      ∑ j ∈ Finset.range (min r k + 1),
        (TauCeti.qPochhammer (q⁻¹ ^ r) q j * TauCeti.qPochhammer (q⁻¹ ^ k) q j * q ^ j) /
          (TauCeti.qPochhammer (q⁻¹ ^ m) q j * TauCeti.qPochhammer (q⁻¹ ^ n) q j *
            TauCeti.qPochhammer q q j) := by
  rw [delsartePhi22_def]
  refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff, not_le, min_lt_iff] at hj
  have hvan : ∀ a : ℕ, a < j → TauCeti.qPochhammer (q⁻¹ ^ a) q j = 0 := fun a ha ↦
    TauCeti.qPochhammer_eq_zero_iff.mpr ⟨a, ha, by rw [← mul_pow, inv_mul_cancel₀ hq, one_pow]⟩
  rcases hj with hrj | hkj
  · rw [hvan r hrj, zero_mul, zero_mul, zero_div]
  · rw [hvan k hkj, mul_zero, zero_mul, zero_div]

private lemma sum_neg_one_pow_qBinom_mul_qBinom (q : ℚ) (hq : q ≠ 0) :
    ∀ {k m : ℕ}, k ≤ m → ∀ v : ℕ,
      ∑ j ∈ Finset.range (v + 1),
        (-1 : ℚ) ^ j * q ^ ((j.choose 2 : ℤ) + (j : ℤ) * ((m : ℤ) + 1 - k - v)) *
          qBinom q k j * qBinom q (m - j) (v - j) = qBinom q (m - k) v := by
  intro k
  induction k with
  | zero =>
    intro m _ v
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [qBinom_zero_left_succ, mul_zero, zero_mul]) (fun h0 ↦
      absurd (Finset.mem_range.mpr (Nat.zero_lt_succ v)) h0)]
    simp
  | succ k ih =>
    intro m hkm v
    cases v with
    | zero => simp
    | succ v =>
      let fA : ℕ → ℚ := fun j ↦
        (-1 : ℚ) ^ j * q ^ ((j.choose 2 : ℤ) + (j : ℤ) * ((m : ℤ) + 1 - k - (v + 1 : ℕ))) *
          qBinom q k j * qBinom q (m - j) (v + 1 - j)
      let fB : ℕ → ℚ := fun j ↦
        (-1 : ℚ) ^ (j + 1) *
          q ^ (((j + 1).choose 2 : ℤ) +
            ((j + 1 : ℕ) : ℤ) * ((m : ℤ) + 1 - (k + 1 : ℕ) - (v + 1 : ℕ))) *
          qBinom q k j * qBinom q (m - (j + 1)) (v + 1 - (j + 1))
      have hsplit : (∑ j ∈ Finset.range (v + 1),
          (-1 : ℚ) ^ (j + 1) *
            q ^ (((j + 1).choose 2 : ℤ) +
              ((j + 1 : ℕ) : ℤ) * ((m : ℤ) + 1 - (k + 1 : ℕ) - (v + 1 : ℕ))) *
            qBinom q (k + 1) (j + 1) * qBinom q (m - (j + 1)) (v + 1 - (j + 1))) =
          (∑ j ∈ Finset.range (v + 1), fA (j + 1)) + ∑ j ∈ Finset.range (v + 1), fB j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hexp : (((j + 1).choose 2 : ℤ) +
              ((j + 1 : ℕ) : ℤ) * ((m : ℤ) + 1 - (k + 1 : ℕ) - (v + 1 : ℕ))) +
            ((j + 1 : ℕ) : ℤ) =
            ((j + 1).choose 2 : ℤ) + ((j + 1 : ℕ) : ℤ) * ((m : ℤ) + 1 - k - (v + 1 : ℕ)) := by
          push_cast; ring
        simp only [fA, fB]
        rw [qBinom_succ_succ, mul_add, add_mul]
        congr 1
        rw [← zpow_natCast q (j + 1)]
        calc (-1 : ℚ) ^ (j + 1) *
              q ^ (((j + 1).choose 2 : ℤ) +
                ((j + 1 : ℕ) : ℤ) * ((m : ℤ) + 1 - (k + 1 : ℕ) - (v + 1 : ℕ))) *
              (q ^ ((j + 1 : ℕ) : ℤ) * qBinom q k (j + 1)) *
              qBinom q (m - (j + 1)) (v + 1 - (j + 1))
            = (-1 : ℚ) ^ (j + 1) *
                (q ^ (((j + 1).choose 2 : ℤ) +
                  ((j + 1 : ℕ) : ℤ) * ((m : ℤ) + 1 - (k + 1 : ℕ) - (v + 1 : ℕ))) *
                  q ^ ((j + 1 : ℕ) : ℤ)) *
                qBinom q k (j + 1) * qBinom q (m - (j + 1)) (v + 1 - (j + 1)) := by ring
          _ = _ := by rw [← zpow_add₀ hq, hexp]
      have hhead : (-1 : ℚ) ^ 0 *
          q ^ (((0 : ℕ).choose 2 : ℤ) +
            (0 : ℤ) * ((m : ℤ) + 1 - (k + 1 : ℕ) - (v + 1 : ℕ))) *
          qBinom q (k + 1) 0 * qBinom q (m - 0) (v + 1 - 0) = fA 0 := by simp [fA]
      have hsum1 : (∑ j ∈ Finset.range (v + 1), fA (j + 1)) + fA 0 = qBinom q (m - k) (v + 1) := by
        rw [← Finset.sum_range_succ' fA (v + 1)]
        exact ih (Nat.le_of_succ_le hkm) (v + 1)
      have hsum2 : ∑ j ∈ Finset.range (v + 1), fB j =
          -(q ^ (((m - 1 - k : ℕ) : ℤ) - (v : ℤ)) * qBinom q (m - 1 - k) v) := by
        have hstep : ∀ j ∈ Finset.range (v + 1), fB j =
            -(q ^ (((m - 1 - k : ℕ) : ℤ) - (v : ℤ))) *
              ((-1 : ℚ) ^ j *
                q ^ ((j.choose 2 : ℤ) + (j : ℤ) * (((m - 1 : ℕ) : ℤ) + 1 - k - v)) *
                qBinom q k j * qBinom q (m - 1 - j) (v - j)) := fun j _ ↦ by
          have hexp2 : ((j + 1).choose 2 : ℤ) +
              ((j + 1 : ℕ) : ℤ) * ((m : ℤ) + 1 - (k + 1 : ℕ) - (v + 1 : ℕ)) =
              (((m - 1 - k : ℕ) : ℤ) - (v : ℤ)) +
                ((j.choose 2 : ℤ) + (j : ℤ) * (((m - 1 : ℕ) : ℤ) + 1 - k - v)) := by
            have hch : (j + 1).choose 2 = j.choose 2 + j := by
              rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
            have hm1 : (1 : ℕ) ≤ m := by omega
            have hmk1 : k ≤ m - 1 := by omega
            rw [hch]; push_cast [hm1, hmk1]; ring
          simp only [fB]
          rw [hexp2, zpow_add₀ hq, pow_succ (-1 : ℚ) j,
            show m - (j + 1) = m - 1 - j by omega, Nat.succ_sub_succ_eq_sub]
          ring
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ih (by omega : k ≤ m - 1) v]; ring
      rw [Finset.sum_range_succ' (fun j ↦ (-1 : ℚ) ^ j *
        q ^ ((j.choose 2 : ℤ) + (j : ℤ) * ((m : ℤ) + 1 - (k + 1 : ℕ) - (v + 1 : ℕ))) *
          qBinom q (k + 1) j * qBinom q (m - j) (v + 1 - j)) (v + 1)]
      rw [hsplit, show (-1 : ℚ) ^ 0 *
          q ^ (((0 : ℕ).choose 2 : ℤ) +
            ((0 : ℕ) : ℤ) * ((m : ℤ) + 1 - (k + 1 : ℕ) - (v + 1 : ℕ))) *
          qBinom q (k + 1) 0 * qBinom q (m - 0) (v + 1 - 0) = fA 0 by simpa using hhead]
      calc (∑ j ∈ Finset.range (v + 1), fA (j + 1)) + ∑ j ∈ Finset.range (v + 1), fB j + fA 0
          = ((∑ j ∈ Finset.range (v + 1), fA (j + 1)) + fA 0) +
              ∑ j ∈ Finset.range (v + 1), fB j := by ring
        _ = qBinom q (m - k) (v + 1) -
              q ^ (((m - 1 - k : ℕ) : ℤ) - (v : ℤ)) * qBinom q (m - 1 - k) v := by
            rw [hsum1, hsum2]; ring
        _ = qBinom q (m - (k + 1)) (v + 1) := by
            set d := m - 1 - k
            rw [show m - k = d + 1 by omega, show m - (k + 1) = d by omega]
            rcases le_or_gt v d with hvd | hdv
            · rw [show (d : ℤ) - (v : ℤ) = ((d - v : ℕ) : ℤ) by omega, zpow_natCast,
                qBinom_succ_succ_dual q d v]; ring
            · rw [qBinom_eq_zero_of_lt q (by omega : d + 1 < v + 1),
                qBinom_eq_zero_of_lt q hdv, qBinom_eq_zero_of_lt q (by omega : d < v + 1)]; ring

private lemma prod_sub_mul_pow_reflect_rat (X Y q : ℚ) (d : ℕ) :
    (∏ t ∈ Finset.range d, (X - Y * q ^ t)) =
      ∑ s ∈ Finset.range (d + 1),
        (-1 : ℚ) ^ (d - s) * q ^ ((d - s).choose 2) * qBinom q d s * X ^ s * Y ^ (d - s) := by
  rw [prod_sub_mul_pow_eq_sum_qBinom X Y q d, ← Finset.sum_range_reflect (fun j ↦
    (-1 : ℚ) ^ j * q ^ (j.choose 2) * qBinom q d j * X ^ (d - j) * Y ^ j) (d + 1)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsd : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [Nat.add_sub_cancel, show d - (d - s) = s by omega, qBinom_symm q hsd]

private lemma normTraceDiff_rankCount_term_pre {q m n r k j : ℕ} (hq : 2 ≤ q)
    (hrm : r ≤ m) (hrn : r ≤ n) (hjr : j ≤ r) :
    (q : ℚ) ^ (j * (m + n + 1 - r - k)) * (rankCount q r k j : ℚ) /
        (TauCeti.qPochhammer (q : ℚ) (q : ℚ) j * (rankCount q m n j : ℚ)) *
        (rankCount q m n r : ℚ) =
      (-1 : ℚ) ^ j * (q : ℚ) ^ (j.choose 2 + j * (m + n + 1 - r - k)) *
        qBinom (q : ℚ) k j * qBinom (q : ℚ) (m - j) (r - j) *
        ∏ s ∈ Finset.range (r - j), ((q : ℚ) ^ n - (q : ℚ) ^ j * (q : ℚ) ^ s) := by
  have hjm : j ≤ m := hjr.trans hrm
  have hjn : j ≤ n := hjr.trans hrn
  have hq1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
  have hqpj_ne : TauCeti.qPochhammer (q : ℚ) (q : ℚ) j ≠ 0 := by
    simpa only [pow_one] using qPochhammer_pow_ne_zero hq1 (c := 1) le_rfl j
  have hqmj_ne : qBinom (q : ℚ) m j ≠ 0 := by
    have hpos : 0 < qBinom q m j := Nat.qBinom_pos q hjm
    have hqb : ((qBinom q m j : ℕ) : ℚ) = qBinom (q : ℚ) m j := by
      simpa only [Nat.coe_castRingHom] using RingHom.map_qBinom (Nat.castRingHom ℚ) q m j
    rw [← hqb]; exact_mod_cast hpos.ne'
  have hprod_ne : (∏ t ∈ Finset.range j, ((q : ℚ) ^ n - (q : ℚ) ^ t)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro t ht
    exact sub_ne_zero.mpr (pow_lt_pow_right₀ hq1 ((Finset.mem_range.mp ht).trans_le hjn)).ne'
  have hsplit_prod : (∏ t ∈ Finset.range r, ((q : ℚ) ^ n - (q : ℚ) ^ t)) =
      (∏ t ∈ Finset.range j, ((q : ℚ) ^ n - (q : ℚ) ^ t)) *
        ∏ s ∈ Finset.range (r - j), ((q : ℚ) ^ n - (q : ℚ) ^ j * (q : ℚ) ^ s) := by
    conv_lhs => rw [show r = j + (r - j) by omega, Finset.prod_range_add]
    congr 1
    exact Finset.prod_congr rfl fun s _ ↦ by rw [← pow_add]
  have hcast_rc : ∀ a b s : ℕ, s ≤ b → (rankCount q a b s : ℚ) =
      qBinom (q : ℚ) a s * ∏ t ∈ Finset.range s, ((q : ℚ) ^ b - (q : ℚ) ^ t) := fun a b s hsb ↦ by
    rw [rankCount_eq_qBinom_mul_prod, Nat.cast_mul]
    have hqa : ((qBinom q a s : ℕ) : ℚ) = qBinom (q : ℚ) a s := by
      simpa only [Nat.coe_castRingHom] using RingHom.map_qBinom (Nat.castRingHom ℚ) q a s
    rw [hqa, Nat.cast_prod]
    congr 1
    exact Finset.prod_congr rfl fun t ht ↦ by
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) ((Finset.mem_range.mp ht).le.trans hsb)),
        Nat.cast_pow, Nat.cast_pow]
  have hrc_rk : (rankCount q r k j : ℚ) =
      qBinom (q : ℚ) r j * qBinom (q : ℚ) k j * (cardGL q j : ℚ) := by
    rw [rankCount_def, Nat.cast_mul, Nat.cast_mul]
    have hqr : ((qBinom q r j : ℕ) : ℚ) = qBinom (q : ℚ) r j := by
      simpa only [Nat.coe_castRingHom] using RingHom.map_qBinom (Nat.castRingHom ℚ) q r j
    have hqk : ((qBinom q k j : ℕ) : ℚ) = qBinom (q : ℚ) k j := by
      simpa only [Nat.coe_castRingHom] using RingHom.map_qBinom (Nat.castRingHom ℚ) q k j
    rw [hqr, hqk]
  rw [hrc_rk, hcast_rc m n j hjn, hcast_rc m n r hrn, hsplit_prod,
    cardGL_rat_eq_qPochhammer (by omega) j]
  have habs : qBinom (q : ℚ) m r * qBinom (q : ℚ) r j =
      qBinom (q : ℚ) m j * qBinom (q : ℚ) (m - j) (r - j) := qBinom_mul_qBinom (q : ℚ) hjr
  have hm1 : TauCeti.qPochhammer (q : ℚ) (q : ℚ) j *
      (qBinom (q : ℚ) m j * ∏ t ∈ Finset.range j, ((q : ℚ) ^ n - (q : ℚ) ^ t)) ≠ 0 :=
    mul_ne_zero hqpj_ne (mul_ne_zero hqmj_ne hprod_ne)
  rw [div_mul_eq_mul_div, div_eq_iff hm1]
  calc (q : ℚ) ^ (j * (m + n + 1 - r - k)) *
        (qBinom (q : ℚ) r j * qBinom (q : ℚ) k j *
          ((-1 : ℚ) ^ j * (q : ℚ) ^ (j.choose 2) * TauCeti.qPochhammer (q : ℚ) (q : ℚ) j)) *
        (qBinom (q : ℚ) m r *
          ((∏ t ∈ Finset.range j, ((q : ℚ) ^ n - (q : ℚ) ^ t)) *
            ∏ s ∈ Finset.range (r - j), ((q : ℚ) ^ n - (q : ℚ) ^ j * (q : ℚ) ^ s)))
      = (-1 : ℚ) ^ j *
          ((q : ℚ) ^ (j.choose 2) * (q : ℚ) ^ (j * (m + n + 1 - r - k))) *
          qBinom (q : ℚ) k j * (qBinom (q : ℚ) m r * qBinom (q : ℚ) r j) *
          (∏ s ∈ Finset.range (r - j), ((q : ℚ) ^ n - (q : ℚ) ^ j * (q : ℚ) ^ s)) *
          (TauCeti.qPochhammer (q : ℚ) (q : ℚ) j *
            ∏ t ∈ Finset.range j, ((q : ℚ) ^ n - (q : ℚ) ^ t)) := by ring
    _ = (-1 : ℚ) ^ j * (q : ℚ) ^ (j.choose 2 + j * (m + n + 1 - r - k)) *
          qBinom (q : ℚ) k j * (qBinom (q : ℚ) m j * qBinom (q : ℚ) (m - j) (r - j)) *
          (∏ s ∈ Finset.range (r - j), ((q : ℚ) ^ n - (q : ℚ) ^ j * (q : ℚ) ^ s)) *
          (TauCeti.qPochhammer (q : ℚ) (q : ℚ) j *
            ∏ t ∈ Finset.range j, ((q : ℚ) ^ n - (q : ℚ) ^ t)) := by rw [← pow_add, habs]
    _ = _ := by ring

private lemma normTraceDiff_rankCount_term_shift {q m n r k j : ℕ} (hq0 : (q : ℚ) ≠ 0)
    (hrm : r ≤ m) (hkn : k ≤ n) (hjr : j ≤ r) :
    (∑ s ∈ Finset.range (r - j + 1),
        (-1 : ℚ) ^ j * (q : ℚ) ^ (j.choose 2 + j * (m + n + 1 - r - k)) *
          qBinom (q : ℚ) k j * qBinom (q : ℚ) (m - j) (r - j) *
          ((-1 : ℚ) ^ (r - j - s) * (q : ℚ) ^ ((r - j - s).choose 2) *
            qBinom (q : ℚ) (r - j) s * ((q : ℚ) ^ n) ^ s * ((q : ℚ) ^ j) ^ (r - j - s))) =
      ∑ i ∈ Finset.range (r + 1), if j ≤ i then
        (-1 : ℚ) ^ (r - i) * (q : ℚ) ^ (i * n + (r - i).choose 2) *
          qBinom (q : ℚ) (m - i) (m - r) *
          ((-1 : ℚ) ^ j * (q : ℚ) ^ ((j.choose 2 : ℤ) + (j : ℤ) * ((m : ℤ) + 1 - k - i)) *
            qBinom (q : ℚ) k j * qBinom (q : ℚ) (m - j) (i - j)) else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun s _ ↦ j + s)
    (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      rw [Finset.mem_range] at hs; omega), Nat.le_add_right j s⟩)
    (fun s₁ _ s₂ _ h ↦ Nat.add_left_cancel h)
    (fun i hi ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨i - j, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun s hs ↦ ?_)
  have hsrj : s ≤ r - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hmul_qb : qBinom (q : ℚ) (m - j) (r - j) * qBinom (q : ℚ) (r - j) s =
      qBinom (q : ℚ) (m - j) (j + s - j) * qBinom (q : ℚ) (m - (j + s)) (m - r) := by
    rw [qBinom_mul_qBinom (q : ℚ) hsrj, Nat.add_sub_cancel_left,
      show m - j - s = m - (j + s) by omega,
      show r - j - s = r - (j + s) by omega,
      ← qBinom_symm (q : ℚ) (by omega : m - r ≤ m - (j + s)),
      show m - (j + s) - (m - r) = r - (j + s) by omega]
  have hzexp : ((j.choose 2 + j * (m + n + 1 - r - k) + (r - (j + s)).choose 2 +
        n * s + j * (r - (j + s)) : ℕ) : ℤ) =
      ((j + s) * n + (r - (j + s)).choose 2 : ℕ) +
        ((j.choose 2 : ℤ) + (j : ℤ) * ((m : ℤ) + 1 - k - (j + s : ℕ))) := by
    have hmnp : ((m + n + 1 - r - k : ℕ) : ℤ) = (m : ℤ) + n + 1 - r - k := by omega
    have hrjs : ((r - (j + s) : ℕ) : ℤ) = (r : ℤ) - (j + s) := by omega
    push_cast; rw [hmnp, hrjs]; ring
  have hq_all : (q : ℚ) ^ (j.choose 2 + j * (m + n + 1 - r - k)) *
        (q : ℚ) ^ ((r - (j + s)).choose 2) *
        (q : ℚ) ^ (n * s) * (q : ℚ) ^ (j * (r - (j + s))) =
      (q : ℚ) ^ (((j + s) * n + (r - (j + s)).choose 2 : ℕ)) *
        (q : ℚ) ^ ((j.choose 2 : ℤ) + (j : ℤ) * ((m : ℤ) + 1 - k - (j + s : ℕ))) := by
    rw [← pow_add, ← pow_add, ← pow_add, ← zpow_natCast, hzexp, zpow_add₀ hq0, zpow_natCast]
  rw [show r - j - s = r - (j + s) by omega]
  calc (-1 : ℚ) ^ j * (q : ℚ) ^ (j.choose 2 + j * (m + n + 1 - r - k)) *
        qBinom (q : ℚ) k j * qBinom (q : ℚ) (m - j) (r - j) *
        ((-1 : ℚ) ^ (r - (j + s)) * (q : ℚ) ^ ((r - (j + s)).choose 2) *
          qBinom (q : ℚ) (r - j) s * ((q : ℚ) ^ n) ^ s * ((q : ℚ) ^ j) ^ (r - (j + s)))
      = (-1 : ℚ) ^ (r - (j + s)) * (-1 : ℚ) ^ j *
          ((q : ℚ) ^ (j.choose 2 + j * (m + n + 1 - r - k)) *
            (q : ℚ) ^ ((r - (j + s)).choose 2) *
            (q : ℚ) ^ (n * s) * (q : ℚ) ^ (j * (r - (j + s)))) *
          qBinom (q : ℚ) k j * (qBinom (q : ℚ) (m - j) (r - j) * qBinom (q : ℚ) (r - j) s) := by
        rw [← pow_mul, ← pow_mul]; ring
    _ = (-1 : ℚ) ^ (r - (j + s)) * (-1 : ℚ) ^ j *
          ((q : ℚ) ^ (((j + s) * n + (r - (j + s)).choose 2 : ℕ)) *
            (q : ℚ) ^ ((j.choose 2 : ℤ) + (j : ℤ) * ((m : ℤ) + 1 - k - (j + s : ℕ)))) *
          qBinom (q : ℚ) k j *
          (qBinom (q : ℚ) (m - j) (j + s - j) * qBinom (q : ℚ) (m - (j + s)) (m - r)) := by
        rw [hq_all, hmul_qb]
    _ = _ := by ring

/-- Rewritten Delsarte ${}_2\phi_2$ formula for `Matrix.normTraceDiffOfNat` (`q ≥ 2`,
`r, k ≤ min m n`):
$h_{m \times n, r, k} = \sum_{j=0}^{\min(r, k)}
\frac{q^{j(m + n + 1 - r - k)} a(r \times k, j, q)}{(q; q)_j \, a(m \times n, j, q)}$. -/
theorem normTraceDiffOfNat_eq_sum_rankCount_div {q m n r k : ℕ} (hq : 2 ≤ q)
    (hr : r ≤ min m n) (hk : k ≤ min m n) :
    normTraceDiffOfNat q m n r k =
      ∑ j ∈ Finset.range (min r k + 1),
        (q : ℚ) ^ (j * (m + n + 1 - r - k)) * (rankCount q r k j : ℚ) /
          (TauCeti.qPochhammer (q : ℚ) (q : ℚ) j * (rankCount q m n j : ℚ)) := by
  have hrm : r ≤ m := hr.trans (min_le_left m n)
  have hrn : r ≤ n := hr.trans (min_le_right m n)
  have hkm : k ≤ m := hk.trans (min_le_left m n)
  have hkn : k ≤ n := hk.trans (min_le_right m n)
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hrc_r : (rankCount q m n r : ℚ) ≠ 0 := by
    exact_mod_cast (rankCount_pos hq hrm hrn).ne'
  rw [normTraceDiffOfNat_def, div_eq_iff hrc_r,
    traceDiffFormula_eq_delsarte (by omega) hrm hkm hkn]
  have hwiden : ∑ j ∈ Finset.range (min r k + 1),
      (q : ℚ) ^ (j * (m + n + 1 - r - k)) * (rankCount q r k j : ℚ) /
        (TauCeti.qPochhammer (q : ℚ) (q : ℚ) j * (rankCount q m n j : ℚ)) =
      ∑ j ∈ Finset.range (r + 1),
        (q : ℚ) ^ (j * (m + n + 1 - r - k)) * (rankCount q r k j : ℚ) /
          (TauCeti.qPochhammer (q : ℚ) (q : ℚ) j * (rankCount q m n j : ℚ)) :=
    Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left r k))) fun j hj hnj ↦ by
      rw [Finset.mem_range] at hj hnj
      rw [rankCount_eq_zero_of_lt_right (by omega : k < j), Nat.cast_zero, mul_zero, zero_div]
  rw [hwiden, Finset.sum_mul]
  have hterm : ∀ j ∈ Finset.range (r + 1),
      (q : ℚ) ^ (j * (m + n + 1 - r - k)) * (rankCount q r k j : ℚ) /
          (TauCeti.qPochhammer (q : ℚ) (q : ℚ) j * (rankCount q m n j : ℚ)) *
          (rankCount q m n r : ℚ) =
        ∑ i ∈ Finset.range (r + 1), if j ≤ i then
          (-1 : ℚ) ^ (r - i) * (q : ℚ) ^ (i * n + (r - i).choose 2) *
            qBinom (q : ℚ) (m - i) (m - r) *
            ((-1 : ℚ) ^ j * (q : ℚ) ^ ((j.choose 2 : ℤ) + (j : ℤ) * ((m : ℤ) + 1 - k - i)) *
              qBinom (q : ℚ) k j * qBinom (q : ℚ) (m - j) (i - j)) else 0 := fun j hj ↦ by
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [normTraceDiff_rankCount_term_pre hq hrm hrn hjr, prod_sub_mul_pow_reflect_rat,
      Finset.mul_sum]
    exact normTraceDiff_rankCount_term_shift hq0 hrm hkn hjr
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.range (r + 1),
      (∑ j ∈ Finset.range (r + 1), if j ≤ i then
        (-1 : ℚ) ^ (r - i) * (q : ℚ) ^ (i * n + (r - i).choose 2) *
          qBinom (q : ℚ) (m - i) (m - r) *
          ((-1 : ℚ) ^ j * (q : ℚ) ^ ((j.choose 2 : ℤ) + (j : ℤ) * ((m : ℤ) + 1 - k - i)) *
            qBinom (q : ℚ) k j * qBinom (q : ℚ) (m - j) (i - j)) else 0) =
        (-1 : ℚ) ^ (r - i) * (q : ℚ) ^ (i * n + (r - i).choose 2) *
          qBinom (q : ℚ) (m - i) (m - r) * qBinom (q : ℚ) (m - k) i := fun i hi ↦ by
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← Finset.sum_filter, show (Finset.range (r + 1)).filter (· ≤ i) = Finset.range (i + 1) by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega,
      ← Finset.mul_sum, sum_neg_one_pow_qBinom_mul_qBinom (q : ℚ) hq0 hkm i]
  rw [Finset.sum_congr rfl hinner, delsarteTraceDiff_eq_sum_range hrm, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hq1 : ((qBinom (q : ℤ) (m - i) (m - r) : ℤ) : ℚ) = qBinom (q : ℚ) (m - i) (m - r) := by
    simpa using RingHom.map_qBinom (Int.castRingHom ℚ) (q : ℤ) (m - i) (m - r)
  have hq2 : ((qBinom (q : ℤ) (m - k) i : ℤ) : ℚ) = qBinom (q : ℚ) (m - k) i := by
    simpa using RingHom.map_qBinom (Int.castRingHom ℚ) (q : ℤ) (m - k) i
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, hq1, hq2]

/-- Rewritten Delsarte ${}_2\phi_2$ formula for `Matrix.normTraceDiff` over a finite field $F$
($r, k \le \min(m, n)$). -/
theorem normTraceDiff_eq_sum_rankCount_div {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hr : r ≤ min m n) (hk : k ≤ min m n) :
    normTraceDiff F m n r k =
      ∑ j ∈ Finset.range (min r k + 1),
        (Fintype.card F : ℚ) ^ (j * (m + n + 1 - r - k)) * (rankCount (Fintype.card F) r k j : ℚ) /
          (TauCeti.qPochhammer (Fintype.card F : ℚ) (Fintype.card F : ℚ) j *
            (rankCount (Fintype.card F) m n j : ℚ)) := by
  rw [normTraceDiff_eq_normTraceDiffOfNat (hk.trans (min_le_left _ _))
    (hk.trans (min_le_right _ _))]
  exact normTraceDiffOfNat_eq_sum_rankCount_div Fintype.one_lt_card hr hk

/-- Infinite-sum form of `Matrix.normTraceDiff_eq_sum_rankCount_div` ($r, k \le \min(m, n)$). -/
theorem normTraceDiff_eq_tsum_rankCount_div {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hr : r ≤ min m n) (hk : k ≤ min m n) :
    normTraceDiff F m n r k =
      ∑' j : ℕ,
        (Fintype.card F : ℚ) ^ (j * (m + n + 1 - r - k)) * (rankCount (Fintype.card F) r k j : ℚ) /
          (TauCeti.qPochhammer (Fintype.card F : ℚ) (Fintype.card F : ℚ) j *
            (rankCount (Fintype.card F) m n j : ℚ)) := by
  rw [normTraceDiff_eq_sum_rankCount_div hr hk]
  refine (tsum_eq_sum fun j hj ↦ ?_).symm
  rw [Finset.mem_range, Nat.lt_succ_iff, not_le, min_lt_iff] at hj
  rcases hj with hrj | hkj
  · rw [rankCount_eq_zero_of_lt_left hrj, Nat.cast_zero, mul_zero, zero_div]
  · rw [rankCount_eq_zero_of_lt_right hkj, Nat.cast_zero, mul_zero, zero_div]

private lemma qPochhammer_inv_pow_eq_rat {q : ℕ} (hq : 1 ≤ q) (a j : ℕ) :
    TauCeti.qPochhammer ((q : ℚ)⁻¹ ^ a) (q : ℚ) j =
      (q : ℚ)⁻¹ ^ (j * a) * ((∏ t ∈ Finset.range j, (q ^ a - q ^ t) : ℕ) : ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  rw [TauCeti.qPochhammer_def]
  have hfac : ∀ t ∈ Finset.range j,
      (1 - (q : ℚ)⁻¹ ^ a * (q : ℚ) ^ t) = (q : ℚ)⁻¹ ^ a * ((q : ℚ) ^ a - (q : ℚ) ^ t) :=
    fun t _ ↦ by rw [mul_sub, ← mul_pow, inv_mul_cancel₀ hq0, one_pow]
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← pow_mul, mul_comm a j]
  congr 1
  rcases le_or_gt j a with hja | haj
  · rw [Nat.cast_prod]
    exact (Finset.prod_congr rfl fun t ht ↦ by
      rw [Nat.cast_sub (Nat.pow_le_pow_right hq ((Finset.mem_range.mp ht).le.trans hja)),
        Nat.cast_pow, Nat.cast_pow]).symm
  · have hL : ((∏ t ∈ Finset.range j, (q ^ a - q ^ t) : ℕ) : ℚ) = 0 := by
      rw [Finset.prod_eq_zero (Finset.mem_range.mpr haj) (Nat.sub_self (q ^ a)), Nat.cast_zero]
    have hR : ∏ t ∈ Finset.range j, ((q : ℚ) ^ a - (q : ℚ) ^ t) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr haj) (sub_self ((q : ℚ) ^ a))
    rw [hL, hR]

/-- Delsarte's ${}_2\phi_2$ representation for `Matrix.normTraceDiffOfNat` ($q \ge 2$,
$r, k \le \min(m, n)$). -/
theorem normTraceDiffOfNat_eq_delsartePhi22 {q m n r k : ℕ} (hq : 2 ≤ q) (hr : r ≤ min m n)
    (hk : k ≤ min m n) :
    normTraceDiffOfNat q m n r k = delsartePhi22 (q : ℚ) r k m n := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hq1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
  rw [normTraceDiffOfNat_eq_sum_rankCount_div hq hr hk, delsartePhi22_eq_sum_range hq0]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans
    ((min_le_left r k).trans (hr.trans (min_le_left m n)))
  have hjn : j ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans
    ((min_le_left r k).trans (hr.trans (min_le_right m n)))
  have hjr : j ≤ r := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (min_le_left r k)
  have hjk : j ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (min_le_right r k)
  rw [qPochhammer_inv_pow_eq_rat (by omega) r j, qPochhammer_inv_pow_eq_rat (by omega) k j,
    qPochhammer_inv_pow_eq_rat (by omega) m j, qPochhammer_inv_pow_eq_rat (by omega) n j]
  have hrank : ∀ a b : ℕ, j ≤ a → j ≤ b →
      ((∏ t ∈ Finset.range j, (q ^ a - q ^ t) : ℕ) : ℚ) *
          ((∏ t ∈ Finset.range j, (q ^ b - q ^ t) : ℕ) : ℚ) =
        (rankCount q a b j : ℚ) * (cardGL q j : ℚ) := fun a b _ _ ↦ by
    rw [← qBinom_mul_cardGL q a j, ← qBinom_mul_cardGL q b j, rankCount_def]
    push_cast; ring
  have hgl_ne : (cardGL q j : ℚ) ≠ 0 := by exact_mod_cast (cardGL_pos hq j).ne'
  have hrc_ne : (rankCount q m n j : ℚ) ≠ 0 := by
    exact_mod_cast (rankCount_pos hq hjm hjn).ne'
  have hqp_ne : TauCeti.qPochhammer (q : ℚ) (q : ℚ) j ≠ 0 := by
    simpa only [pow_one] using qPochhammer_pow_ne_zero hq1 (c := 1) le_rfl j
  have hqpow : (q : ℚ)⁻¹ ^ (j * r) * (q : ℚ)⁻¹ ^ (j * k) * (q : ℚ) ^ j /
      ((q : ℚ)⁻¹ ^ (j * m) * (q : ℚ)⁻¹ ^ (j * n)) = (q : ℚ) ^ (j * (m + n + 1 - r - k)) := by
    have hsum_rk : m + n + 1 - r - k + r + k = m + n + 1 := by
      have : r + k ≤ m + n := Nat.add_le_add (hr.trans (min_le_left m n))
        (hk.trans (min_le_right m n))
      omega
    have hmnrk : j * (m + n + 1 - r - k) + j * r + j * k = j * m + j * n + j := by nlinarith
    rw [inv_pow, inv_pow, inv_pow, inv_pow]
    field_simp
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  calc (q : ℚ) ^ (j * (m + n + 1 - r - k)) * (rankCount q r k j : ℚ) /
        (TauCeti.qPochhammer (q : ℚ) (q : ℚ) j * (rankCount q m n j : ℚ))
      = ((q : ℚ) ^ (j * (m + n + 1 - r - k)) *
            ((rankCount q r k j : ℚ) * (cardGL q j : ℚ))) /
          (TauCeti.qPochhammer (q : ℚ) (q : ℚ) j *
            ((rankCount q m n j : ℚ) * (cardGL q j : ℚ))) := by field_simp
    _ = ((q : ℚ)⁻¹ ^ (j * r) * (q : ℚ)⁻¹ ^ (j * k) * (q : ℚ) ^ j /
            ((q : ℚ)⁻¹ ^ (j * m) * (q : ℚ)⁻¹ ^ (j * n))) *
          (((∏ t ∈ Finset.range j, (q ^ r - q ^ t) : ℕ) : ℚ) *
            ((∏ t ∈ Finset.range j, (q ^ k - q ^ t) : ℕ) : ℚ)) /
          (TauCeti.qPochhammer (q : ℚ) (q : ℚ) j *
            (((∏ t ∈ Finset.range j, (q ^ m - q ^ t) : ℕ) : ℚ) *
              ((∏ t ∈ Finset.range j, (q ^ n - q ^ t) : ℕ) : ℚ))) := by
          rw [hqpow, hrank r k hjr hjk, hrank m n hjm hjn]
    _ = _ := by
          have hm0 : ((∏ t ∈ Finset.range j, (q ^ m - q ^ t) : ℕ) : ℚ) *
              ((∏ t ∈ Finset.range j, (q ^ n - q ^ t) : ℕ) : ℚ) ≠ 0 := by
            rw [hrank m n hjm hjn]; exact mul_ne_zero hrc_ne hgl_ne
          field_simp

/-- Delsarte's ${}_2\phi_2$ representation for `Matrix.normTraceDiff` over a finite field $F$
($r, k \le \min(m, n)$). -/
theorem normTraceDiff_eq_delsartePhi22 {F : Type*} [Field F] [Fintype F] {m n r k : ℕ}
    (hr : r ≤ min m n) (hk : k ≤ min m n) :
    normTraceDiff F m n r k = delsartePhi22 (Fintype.card F : ℚ) r k m n := by
  rw [normTraceDiff_eq_normTraceDiffOfNat (hk.trans (min_le_left _ _))
    (hk.trans (min_le_right _ _))]
  exact normTraceDiffOfNat_eq_delsartePhi22 Fintype.one_lt_card hr hk

/-- Concrete symmetry and ${}_2\phi_2$ witness over $\mathbb{F}_2$:
$h_{2 \times 3, 2, 1} = h_{2 \times 3, 1, 2} = {}_2\phi_2 = -1/7$. -/
theorem normTraceDiff_two_three_two_one_zmod_two :
    normTraceDiff (ZMod 2) 2 3 2 1 = -1 / 7 ∧
      normTraceDiff (ZMod 2) 2 3 1 2 = -1 / 7 ∧
      delsartePhi22 (2 : ℚ) 2 1 2 3 = -1 / 7 := by
  have h1 : normTraceDiff (ZMod 2) 2 3 2 1 = -1 / 7 := by
    rw [normTraceDiff_def, traceDiff_two_three_two_one_zmod_two.1, ZMod.card,
      show rankCount 2 2 3 2 = 42 from by decide]
    norm_num
  have h2 : normTraceDiff (ZMod 2) 2 3 1 2 = -1 / 7 := by
    rw [← normTraceDiff_symm (F := ZMod 2) (by omega) (by omega), h1]
  have hd := normTraceDiff_eq_delsartePhi22 (F := ZMod 2)
    (m := 2) (n := 3) (r := 2) (k := 1) (by omega) (by omega)
  rw [ZMod.card, h1] at hd
  exact ⟨h1, h2, hd.symm⟩

end DelsarteSymmetryAndPhi22

end Papers.arxiv_2407_14273
