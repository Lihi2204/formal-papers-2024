module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengtang Tan, Shouchuan Zhang,
   "Classification of quasi-affine Generalized Dynkin Diagrams with Rank $3$ and Rank $2$",
   arXiv:2406.12867 (v1), https://arxiv.org/abs/2406.12867. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12867.Defs

/-!
# Section 0 Preliminaries and Shared API Lemmas for `arXiv:2406.12867`

Proves all formalizable preliminary statements, worked examples, and foundational equivalences in
Section 0 (`Introduction and Preliminaries`, `main.tex` L54–190) of Tan and Zhang
(`arXiv:2406.12867v1`), together with multiplicative-order, simple-chain, and quasi-affine API
lemmas consumed by downstream shards `p1` (Section 1), `p2` (Section 2), and `p3` (Sections 3–4).
-/

public section

open scoped Matrix
open NicholsAlgebra
open NicholsAlgebra.GeneralizedDynkinDiagram
open PaperLib.NicholsAlgebra
open PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram

namespace Papers.arxiv_2406_12867

/-! ### 1. Multiplicative order (`elemOrder`) and `R_m` API lemmas -/

@[simp]
theorem elemOrder_one {G : Type*} [CommGroup G] : elemOrder (1 : G) = 1 := by
  rw [elemOrder_def]
  exact mulOrderENat_one

@[simp]
theorem elemOrder_inv {G : Type*} [CommGroup G] (x : G) : elemOrder x⁻¹ = elemOrder x := by
  rw [elemOrder_def, elemOrder_def]
  exact mulOrderENat_inv x

theorem elemOrder_eq_one_iff {G : Type*} [CommGroup G] {x : G} :
    elemOrder x = 1 ↔ x = 1 := by
  constructor
  · intro h
    rw [elemOrder_def] at h
    change mulOrderENat x = ((1 : ℕ) : ℕ∞) at h
    have hp := (mulOrderENat_eq_coe_iff (by decide : 1 ≤ 1)).mp h
    simpa using hp.pow_eq_one
  · rintro rfl
    exact elemOrder_one

theorem one_lt_elemOrder_iff {G : Type*} [CommGroup G] {x : G} :
    1 < elemOrder x ↔ x ≠ 1 := by
  constructor
  · intro h hx
    subst hx
    rw [elemOrder_one] at h
    exact lt_irrefl _ h
  · intro hx
    by_cases htop : elemOrder x = ⊤
    · rw [htop]; exact ENat.natCast_lt_top 1
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
      have hm_symm : elemOrder x = (m : ℕ∞) := hm.symm
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm_eq0 : m = 0 := by omega
        rw [elemOrder_def, hm_eq0] at hm_symm
        exact mulOrderENat_ne_zero x hm_symm
      have hm_ne1 : m ≠ 1 := by
        intro hm1
        rw [hm1] at hm_symm
        exact hx (elemOrder_eq_one_iff.mp hm_symm)
      rw [hm_symm]
      exact Nat.cast_lt.mpr (by omega)

theorem two_lt_elemOrder_iff {K : Type*} [Field K] {x : Kˣ} :
    2 < elemOrder x ↔ (x : K) ^ 2 ≠ 1 := by
  rw [elemOrder_def]
  constructor
  · intro h hx2
    have hpow : x ^ 2 = 1 := Units.ext (by simpa using hx2)
    have hfin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hpow⟩
    have hord_le : orderOf x ≤ 2 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hpow)
    rw [mulOrderENat_of_isOfFinOrder hfin] at h
    have hlt : 2 < orderOf x := Nat.cast_lt.mp (by exact h)
    omega
  · intro hx2
    have hx1 : x ≠ 1 := by
      intro h1; apply hx2; rw [h1, Units.val_one, one_pow]
    by_cases htop : mulOrderENat x = ⊤
    · rw [htop]; exact ENat.natCast_lt_top 2
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
      have hm_symm : mulOrderENat x = (m : ℕ∞) := hm.symm
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hm_eq0 : m = 0 := by omega
        rw [hm_eq0] at hm_symm
        exact mulOrderENat_ne_zero x hm_symm
      have hprim := (mulOrderENat_units_eq_coe_iff hm_pos).mp hm_symm
      have hm_ne1 : m ≠ 1 := fun h1 ↦ hx1 (Units.ext (by simpa [h1] using hprim.pow_eq_one))
      have hm_ne2 : m ≠ 2 := fun h2 ↦ hx2 (by simpa [h2] using hprim.pow_eq_one)
      rw [hm_symm]
      change ((2 : ℕ) : ℕ∞) < (m : ℕ∞)
      exact Nat.cast_lt.mpr (by omega)

theorem three_lt_elemOrder_iff {K : Type*} [Field K] {x : Kˣ} :
    3 < elemOrder x ↔ (x : K) ^ 2 ≠ 1 ∧ (x : K) ^ 3 ≠ 1 := by
  constructor
  · intro h
    refine ⟨two_lt_elemOrder_iff.mp (lt_trans (by decide : (2 : ℕ∞) < 3) h), fun hx3 ↦ ?_⟩
    rw [elemOrder_def] at h
    have hpow : x ^ 3 = 1 := Units.ext (by simpa using hx3)
    have hfin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, hpow⟩
    have hord_le : orderOf x ≤ 3 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hpow)
    rw [mulOrderENat_of_isOfFinOrder hfin] at h
    have hlt : 3 < orderOf x := Nat.cast_lt.mp (by exact h)
    omega
  · rintro ⟨hx2, hx3⟩
    have h2 : 2 < elemOrder x := two_lt_elemOrder_iff.mpr hx2
    rw [elemOrder_def] at h2 ⊢
    by_cases htop : mulOrderENat x = ⊤
    · rw [htop]; exact ENat.natCast_lt_top 3
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
      have hm_symm : mulOrderENat x = (m : ℕ∞) := hm.symm
      rw [hm_symm] at h2 ⊢
      have hm_gt2 : 2 < m := Nat.cast_lt.mp (by exact h2)
      have hprim := (mulOrderENat_units_eq_coe_iff (by omega : 1 ≤ m)).mp hm_symm
      have hm_ne3 : m ≠ 3 := fun h3 ↦ hx3 (by simpa [h3] using hprim.pow_eq_one)
      change ((3 : ℕ) : ℕ∞) < (m : ℕ∞)
      exact Nat.cast_lt.mpr (by omega)

theorem IsPrimRoot.elemOrder_eq {K : Type*} [CommRing K] {m : ℕ} {x : Kˣ}
    (h : IsPrimRoot m x) (hm : 0 < m) : elemOrder x = (m : ℕ∞) := by
  rw [elemOrder_def, mulOrderENat_units_eq_coe_iff hm]
  exact isPrimRoot_iff.mp h

@[simp]
theorem elemOrder_neg_one {K : Type*} [Field K] [CharZero K] :
    elemOrder (-1 : Kˣ) = 2 := by
  rw [elemOrder_def, mulOrderENat_units_eq_two_iff]
  simp

/-! ### 2. Simple chains `C_{n, q, S}` and Section 0 worked examples (`main.tex` L77–163) -/

/-- Whenever `q ≠ 1`, `simpleChainC n q S` (`n ≥ 2`) is a simple chain (`main.tex` L93–95). -/
theorem isSimpleChainGDD_simpleChainC {K : Type*} [CommRing K] {n : ℕ}
    (hn : 2 ≤ n) {q : Kˣ} (hq : q ≠ 1) (S : Finset (Fin n)) :
    IsSimpleChainGDD hn (simpleChainC n q S) := by
  rw [isSimpleChainGDD_iff, simpleChainC_eq]
  exact isSimpleChain_simpleChainGDD hn hq S

/-- For every `n ≥ 2`, `q : Kˣ`, and `S : Finset (Fin n)`, the right-endpoint parameter
`q_{n,n}^2 \widetilde{q}_{n-1,n}` of `C_{n, q, S}` equals `q` (`main.tex` L90). -/
@[simp]
theorem simpleChainRightParam_simpleChainC {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (q : Kˣ) (S : Finset (Fin n)) :
    simpleChainRightParam hn (simpleChainC n q S) = q := by
  rw [simpleChainRightParam_def, simpleChainC_eq]
  have hnlt : ¬ (⟨n - 1, by omega⟩ : Fin n).1 + 1 < n := by dsimp; omega
  have hsucc : (⟨n - 1, by omega⟩ : Fin n).1 = (⟨n - 2, by omega⟩ : Fin n).1 + 1 := by
    dsimp; omega
  rw [simpleChainGDD_vertexLabel_of_not_lt q S hnlt, simpleChainGDD_edgeLabel_succ q S hsucc]
  by_cases hmem : (⟨n - 1, by omega⟩ : Fin n) ∈ S <;> simp [hmem, sq]

/-- Virtual left-boundary edge `\widetilde{q}_{1,0}` of `C_{n, q, S}` (`n ≥ 2`, `main.tex` L95):
equals `q` when `0 ∈ S` and `q⁻¹` when `0 ∉ S`. -/
@[simp]
theorem simpleChainLeftVirtualEdge_simpleChainC {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (q : Kˣ) (S : Finset (Fin n)) :
    simpleChainLeftVirtualEdge hn (simpleChainC n q S) =
      if (⟨0, by omega⟩ : Fin n) ∈ S then q else q⁻¹ := by
  classical
  rw [simpleChainLeftVirtualEdge_def, simpleChainC_eq]
  have hlt0 : (⟨0, by omega⟩ : Fin n).1 + 1 < n := by dsimp; omega
  have hsucc : (⟨1, by omega⟩ : Fin n).1 = (⟨0, by omega⟩ : Fin n).1 + 1 := rfl
  rw [simpleChainGDD_vertexLabel_of_lt q S hlt0, simpleChainGDD_edgeLabel_succ q S hsucc]
  have hfin1 : (⟨(⟨0, by omega⟩ : Fin n).1 + 1, hlt0⟩ : Fin n) = ⟨1, by omega⟩ := rfl
  rw [hfin1]
  by_cases h0 : (⟨0, by omega⟩ : Fin n) ∈ S <;>
    by_cases h1 : (⟨1, by omega⟩ : Fin n) ∈ S
  · simp [h0, h1, sq]
  · by_cases hqq : q = q⁻¹
    · have hqq' : q⁻¹ = q := hqq.symm
      have hmul : q * q = 1 := by
        calc
          q * q = q * q⁻¹ := by nth_rw 2 [hqq]
          _ = 1 := mul_inv_cancel q
      simp [h0, h1, hqq', sq, hmul]
    · simp [h0, h1, hqq]
  · by_cases hqq : q⁻¹ = q
    · have hmul : q * q = 1 := by
        calc
          q * q = q * q⁻¹ := by rw [hqq]
          _ = 1 := mul_inv_cancel q
      simp [h0, h1, hqq, sq, hmul]
    · simp [h0, h1, hqq]
  · simp [h0, h1, sq]

/-- When `(q : K) ^ 2 ≠ 1`, for consecutive vertices `j.1 = i.1 + 1`,
`edgeLabel i j = q ↔ j ∈ S` (`main.tex` L93–95). -/
theorem simpleChainC_edgeLabel_eq_q_iff {K : Type*} [CommRing K] {n : ℕ} {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) (S : Finset (Fin n)) {i j : Fin n} (h : j.1 = i.1 + 1) :
    (simpleChainC n q S).edgeLabel i j = q ↔ j ∈ S := by
  have hne : q⁻¹ ≠ q := by
    intro heq
    apply hq2
    have hmul : q ^ 2 = 1 := by
      rw [sq]
      calc
        q * q = q * q⁻¹ := by rw [heq]
        _ = 1 := mul_inv_cancel q
    have hv := congrArg Units.val hmul
    simpa using hv
  rw [simpleChainC_eq, simpleChainGDD_edgeLabel_succ q S h]
  by_cases hj : j ∈ S <;> simp [hj, hne]

/-- **Section 0 Worked Example 1 (`j = 0`, `S = ∅`, `main.tex` L98–124)**: every vertex of
`C_{n, q, ∅}` carries `q` and every consecutive edge carries `q⁻¹`. -/
@[simp]
theorem simpleChainC_empty_vertexLabel {K : Type*} [CommRing K] {n : ℕ} (q : Kˣ) (k : Fin n) :
    (simpleChainC n q ∅).vertexLabel k = q := by
  rw [simpleChainC_eq]
  by_cases hk : k.1 + 1 < n
  · rw [simpleChainGDD_vertexLabel_of_lt q ∅ hk]; simp
  · rw [simpleChainGDD_vertexLabel_of_not_lt q ∅ hk]; simp

theorem simpleChainC_empty_edgeLabel_succ {K : Type*} [CommRing K] {n : ℕ} (q : Kˣ)
    {i j : Fin n} (h : j.1 = i.1 + 1) :
    (simpleChainC n q ∅).edgeLabel i j = q⁻¹ := by
  rw [simpleChainC_eq]
  simp [simpleChainGDD_edgeLabel_succ q ∅ h]

/-- **Section 0 Worked Example 2 (`j = n`, `S = Finset.univ`, `main.tex` L128–154)**: in
`C_{n, q, {1, …, n}}`, vertices `0, …, n - 2` carry `q⁻¹`, vertex `n - 1` carries `-1`, and every
consecutive edge carries `q`. -/
theorem simpleChainC_univ_vertexLabel_of_lt {K : Type*} [CommRing K] {n : ℕ} (q : Kˣ)
    {k : Fin n} (hk : k.1 + 1 < n) :
    (simpleChainC n q Finset.univ).vertexLabel k = q⁻¹ := by
  rw [simpleChainC_eq, simpleChainGDD_vertexLabel_of_lt q Finset.univ hk]
  simp

theorem simpleChainC_univ_vertexLabel_of_not_lt {K : Type*} [CommRing K] {n : ℕ} (q : Kˣ)
    {k : Fin n} (hk : ¬ k.1 + 1 < n) :
    (simpleChainC n q Finset.univ).vertexLabel k = -1 := by
  rw [simpleChainC_eq, simpleChainGDD_vertexLabel_of_not_lt q Finset.univ hk]
  simp

theorem simpleChainC_univ_edgeLabel_succ {K : Type*} [CommRing K] {n : ℕ} (q : Kˣ)
    {i j : Fin n} (h : j.1 = i.1 + 1) :
    (simpleChainC n q Finset.univ).edgeLabel i j = q := by
  rw [simpleChainC_eq]
  simp [simpleChainGDD_edgeLabel_succ q Finset.univ h]

/-- **Section 0 Rank-1 Convention (`n = 1`, `main.tex` L161–162)**: `C_{1, q, S}` has sole vertex
label `-1` when `0 ∈ S` and `q` when `0 ∉ S`. -/
theorem simpleChainC_one_eq_mkGDD1 {K : Type*} [CommRing K] (q : Kˣ) (S : Finset (Fin 1)) :
    simpleChainC 1 q S = mkGDD1 (if (0 : Fin 1) ∈ S then -1 else q) := by
  rw [simpleChainC_eq, mkGDD1_eq]
  ext i j
  · have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp
  · have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj
    simp

/-! ### 3. Explicit rank-2 simple-chain failure criteria for Section 3 (`Lemma 3.2`, `Mainrank2`) -/

@[simp]
theorem simpleChainFailsAt0_mkGDD2_iff {K : Type*} [Field K] (d₀ e₀₁ d₁ : Kˣ) :
    SimpleChainFailsAt0 (mkGDD2 d₀ e₀₁ d₁) ↔ d₀ * e₀₁ ≠ 1 ∧ d₀ ≠ -1 := by
  rw [simpleChainFailsAt0_def, simpleChainCondAt_iff, mkGDD2_eq,
    simpleChainVertexCond_of_zero (by decide) _ rfl]
  have h1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  rw [h1, mkFin2_vertexLabel_zero, mkFin2_edgeLabel_zero_one, mul_eq_zero, not_or]
  refine and_congr ?_ ?_
  · rw [sub_eq_zero]
    exact ⟨fun h heq ↦ h (by simpa using congrArg Units.val heq),
      fun h heq ↦ h (Units.ext (by simpa using heq))⟩
  · constructor
    · intro h heq; apply h; rw [heq]; simp
    · intro h heq; apply h; exact Units.ext (by simpa using eq_neg_of_add_eq_zero_left heq)

@[simp]
theorem simpleChainFailsAt1_mkGDD2_iff {K : Type*} [Field K] (d₀ e₀₁ d₁ : Kˣ) :
    SimpleChainFailsAt1 (mkGDD2 d₀ e₀₁ d₁) ↔ d₁ * e₀₁ ≠ 1 ∧ d₁ ≠ -1 := by
  rw [simpleChainFailsAt1_def, simpleChainCondAt_iff, mkGDD2_eq,
    simpleChainVertexCond_of_last (by decide) _ rfl]
  have h0 : (⟨2 - 2, by omega⟩ : Fin 2) = 0 := rfl
  rw [h0, mkFin2_vertexLabel_one, mkFin2_edgeLabel_one_zero, mul_eq_zero, not_or]
  refine and_congr ?_ ?_
  · rw [sub_eq_zero]
    exact ⟨fun h heq ↦ h (by simpa using congrArg Units.val heq),
      fun h heq ↦ h (Units.ext (by simpa using heq))⟩
  · constructor
    · intro h heq; apply h; rw [heq]; simp
    · intro h heq; apply h; exact Units.ext (by simpa using eq_neg_of_add_eq_zero_left heq)

/-! ### 4. Section 0 foundational equivalences (`main.tex` L57–58, L164–173) -/

/-- **Wu–Zhang–Zhang equivalence (`main.tex` L57–58, `[WZZ15b]`)**: for a connected diagonal
braiding `q` of rank `n ≥ 2` over a field `K` of characteristic zero whose entries have finite
multiplicative order, `𝔏(V)` (`nicholsBraidedLieAlgebra (valMatrix q)`) is finite-dimensional over
`K` if and only if its GDD is arithmetic. -/
theorem nicholsBraidedLie_finite_iff_isArithmeticGDD {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) (q : Matrix (Fin n) (Fin n) Kˣ)
    (hconn : (gddOfBraiding q).IsConnected)
    (hord : ∀ i j : Fin n, IsOfFinOrder (q i j)) :
    Module.Finite K (nicholsBraidedLieAlgebra (valMatrix q)) ↔
      IsArithmeticGDD (gddOfBraiding q) := by
  have _ : Nontrivial (Fin n) :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by simpa using congrArg Fin.val h⟩
  rw [gddOfBraiding_eq] at hconn ⊢
  have hgraph : (diagramGraph q).Connected := by
    rw [isConnected_iff] at hconn
    have hgeq : diagramGraph q = (ofBraiding q).graph := by
      ext i j
      rw [diagramGraph_adj, graph_adj]
      constructor
      · rintro ⟨hij, hmut⟩
        rwa [ofBraiding_edgeLabel_of_ne q hij]
      · intro h
        have hij : i ≠ j := fun heq ↦ by subst heq; simp at h
        rw [ofBraiding_edgeLabel_of_ne q hij] at h
        exact ⟨hij, h⟩
    rwa [hgeq]
  rw [isArithmeticGDD_iff, isArithmetic_ofBraiding_iff]
  exact finite_nicholsBraidedLieAlgebra_iff_isArithmeticBraiding_of_connected q hgraph hord

/-- **Classical vs. Exceptional Dichotomy (`main.tex` L164–165)**: every connected GDD is either
classical or exceptional, and never both; moreover every classical GDD is arithmetic. -/
theorem isClassicalGDD_or_isExceptionalGDD {K : Type*} [CommRing K] {n : ℕ} {D : GDD n K}
    (hconn : D.IsConnected) : IsClassicalGDD D ∨ IsExceptionalGDD D := by
  by_cases hcl : IsClassicalGDD D
  · exact Or.inl hcl
  · exact Or.inr (isExceptionalGDD_iff.mpr ⟨hconn, hcl⟩)

theorem not_isClassicalGDD_and_isExceptionalGDD {K : Type*} [CommRing K] {n : ℕ} (D : GDD n K) :
    ¬ (IsClassicalGDD D ∧ IsExceptionalGDD D) := by
  rw [isExceptionalGDD_iff]
  exact fun ⟨hcl, _, hncl⟩ ↦ hncl hcl

theorem IsClassicalGDD.isArithmeticGDD {K : Type*} [Field K] [CharZero K] {n : ℕ} {D : GDD n K}
    (hcl : IsClassicalGDD D) : IsArithmeticGDD D := by
  rw [isClassicalGDD_iff] at hcl
  rw [isArithmeticGDD_iff]
  exact heckenberger_classical_isArithmetic hcl

/-- **Quasi-Affine Nichols & Braided Lie Algebra Characterization (`main.tex` L168–173)**: if a
diagonal braiding `q` on `Fin n` is quasi-affine (`IsQuasiAffineBraiding q`) and its entries have
finite multiplicative order, then both `𝔅(V)` and `𝔏(V)` are infinite-dimensional over `K`, while
for every proper induced sub-braiding `q.submatrix f f` (`¬ Function.Surjective f`), both
`𝔅(V_f)` and `𝔏(V_f)` are finite-dimensional over `K`. -/
theorem quasiAffineBraiding_infinite_and_proper_sub_finite {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {q : Matrix (Fin n) (Fin n) Kˣ} (hqa : IsQuasiAffineBraiding q)
    (hord : ∀ i j : Fin n, IsOfFinOrder (q i j)) :
    ¬ Module.Finite K (NicholsAlgebra (valMatrix q)) ∧
      ¬ Module.Finite K (nicholsBraidedLieAlgebra (valMatrix q)) ∧
      ∀ {m : ℕ} (f : Fin m ↪ Fin n), ¬ Function.Surjective f →
        Module.Finite K (NicholsAlgebra (valMatrix (q.submatrix f f))) ∧
          Module.Finite K (nicholsBraidedLieAlgebra (valMatrix (q.submatrix f f))) := by
  rw [isQuasiAffineBraiding_iff] at hqa
  refine ⟨IsQuasiAffine.not_finite_nicholsAlgebra hqa rfl,
    IsQuasiAffine.not_finite_nicholsBraidedLieAlgebra hqa rfl,
    fun f hnsurj ↦ ⟨IsQuasiAffine.finite_nicholsAlgebra_submatrix hqa rfl hord f hnsurj,
      IsQuasiAffine.finite_nicholsBraidedLieAlgebra_submatrix hqa rfl hord f hnsurj⟩⟩

/-- Rank-2 quasi-affine GDD characterization via Heckenberger's Table 1 (`p3` spine). -/
theorem isQuasiAffineGDD_rank2_iff {K : Type*} [Field K] [CharZero K] (D : GDD 2 K) :
    IsQuasiAffineGDD D ↔
      D.IsConnected ∧ ¬ IsRankTwoTableA1GDD D ∧ D.vertexLabel 0 ≠ 1 ∧ D.vertexLabel 1 ≠ 1 := by
  rw [isQuasiAffineGDD_iff, isRankTwoTableA1GDD_iff]
  exact isQuasiAffine_fin2_iff_not_isHeckenbergerRankTwoGDD D

/-- Rank-3 quasi-affine GDD characterization via Heckenberger's Table 2 (`p2` spine). -/
theorem isQuasiAffineGDD_rank3_iff {K : Type*} [Field K] [CharZero K] (D : GDD 3 K) :
    IsQuasiAffineGDD D ↔
      D.IsConnected ∧ ¬ IsRankThreeTableA2GDD D ∧
        ∀ k : Fin 3, IsArithmeticGDD (D.omitVertex k) := by
  simp only [isQuasiAffineGDD_iff, isRankThreeTableA2GDD_iff, isArithmeticGDD_iff]
  exact isQuasiAffine_fin3_iff_not_isHeckenbergerRankThreeGDD D

/-- Unconditional Section 0 non-vacuity witness (proved under standard Lean axioms alone): over
`ℚ`, `C_{2, 2, ∅}` (`[2] —(1/2)— [2]`) is a connected arithmetic simple chain, while `[2] —(2)— [2]`
is a connected quasi-affine rank-2 GDD failing both simple-chain endpoint conditions. -/
theorem section0_nonvacuity_witness :
    let u : ℚˣ := Units.mk0 2 (by decide)
    IsSimpleChainGDD (by decide : 2 ≤ 2) (simpleChainC 2 u ∅) ∧
      IsArithmeticGDD (simpleChainC 2 u ∅) ∧
      IsQuasiAffineGDD (mkGDD2 u u u) ∧
      HasTwoSimpleChainFailures (mkGDD2 u u u) := by
  intro u
  have hu1 : u ≠ 1 := by
    intro h; have hv := congrArg Units.val h; norm_num [u] at hv
  have hsample := sampleQuasiAffineAndArithmetic_fin2
  have heq_a2 : simpleChainC 2 u ∅ = drinfeldJimboA2GDD u := by
    rw [drinfeldJimboA2GDD_def]
    ext i j
    · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl <;> simp
    · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · simp
      · simp
      · rw [(simpleChainC 2 u ∅).edgeLabel_symm]
        simp
      · simp
  refine ⟨isSimpleChainGDD_simpleChainC (by decide) hu1 ∅, ?_, ?_, ?_⟩
  · rw [isArithmeticGDD_iff, heq_a2]
    exact hsample.1
  · rw [isQuasiAffineGDD_iff, mkGDD2_eq]
    exact hsample.2.1
  · rw [hasTwoSimpleChainFailures_iff, simpleChainFailsAt0_mkGDD2_iff,
      simpleChainFailsAt1_mkGDD2_iff]
    have hmul : u * u ≠ 1 := by
      intro h; have hv := congrArg Units.val h; norm_num [u] at hv
    have hneg : u ≠ -1 := by
      intro h; have hv := congrArg Units.val h; norm_num [u] at hv
    exact ⟨⟨hmul, hneg⟩, ⟨hmul, hneg⟩⟩

end Papers.arxiv_2406_12867
