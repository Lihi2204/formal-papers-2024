module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lazar, Svante Linusson,
   "Set-Valued Catalan Combinatorics", arXiv:2410.04860, https://arxiv.org/abs/2410.04860, DOI:
   https://doi.org/10.1137/24m1700533. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04860.TableauTriple
public import Papers.arxiv_2410_04860.LinearExtensionsComaj

/-!
# Equidistribution of Set-Valued Descents Under Tableau Conjugation

This module formalizes Section 7 of `arXiv:2410.04860`:
skew-slice decomposition of `SetValuedSYTTriple`, conjugation of subshape chains, corners, and
skew-slice linear extensions via flag-$h$-vector descent equidistribution, yielding the global
descent-preserving conjugation bijection `transposeSetValuedSYTEquiv`, the fiber bijection
`equivSetValuedSYTTransposeDescentSet`, and the $q$-comajor
symmetry `sum_comaj_pow_setValuedSYT_transpose`.

## Main declarations

- `Papers.arxiv_2410_04860.SubshapeChain`,
  `Papers.arxiv_2410_04860.transposeSetValuedSYTEquiv`,
  `Papers.arxiv_2410_04860.descentSet_transposeSetValuedSYTEquiv`,
  `Papers.arxiv_2410_04860.equivSetValuedSYTTransposeDescentSet`,
  `Papers.arxiv_2410_04860.comaj_transposeSetValuedSYTEquiv`,
  `Papers.arxiv_2410_04860.sum_comaj_pow_setValuedSYT_transpose`.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860`,
Section 7 `\label{thm:Equidistribution}`, lines 905–925).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04860

open Order TauCeti

/-! ### Global descent-preserving linear-extension equivalence and lexicographic cell labeling -/

private noncomputable def equivLinearExtensionOfOrderIso {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] {n : ℕ} {ω₁ : P ≃ Fin n} {ω₂ : Q ≃ Fin n} (e : P ≃o Q)
    (hω₁ : IsNaturalLabeling ω₁) (hω₂ : IsNaturalLabeling ω₂) :
    {T : Fin n ≃ P // T.IsLinearExtension} ≃ {T' : Fin n ≃ Q // T'.IsLinearExtension} :=
  let f₁ : {T : Fin n ≃ P // T.IsLinearExtension} → Finset (Fin n) :=
    fun T ↦ Equiv.Perm.descentSet (T.1.trans ω₁)
  let f₂ : {T' : Fin n ≃ Q // T'.IsLinearExtension} → Finset (Fin n) :=
    fun T' ↦ Equiv.Perm.descentSet (T'.1.trans ω₂)
  let eFib (D : Finset (Fin n)) : {T // f₁ T = D} ≃ {T' // f₂ T' = D} :=
    { toFun := fun ⟨⟨T, hT⟩, hD⟩ ↦
        let U := Order.equivLinearExtensionDescentSetOfOrderIso e hω₁ hω₂ D ⟨T, hT, hD⟩
        ⟨⟨U.1, U.2.1⟩, U.2.2⟩
      invFun := fun ⟨⟨T', hT'⟩, hD⟩ ↦
        let U := (Order.equivLinearExtensionDescentSetOfOrderIso e hω₁ hω₂ D).symm ⟨T', hT', hD⟩
        ⟨⟨U.1, U.2.1⟩, U.2.2⟩
      left_inv := fun ⟨⟨T, hT⟩, hD⟩ ↦ by
        dsimp only
        have h := (Order.equivLinearExtensionDescentSetOfOrderIso e hω₁ hω₂ D).left_inv
          ⟨T, hT, hD⟩
        exact Subtype.ext (Subtype.ext
          (Equiv.ext fun i ↦ congrFun (congrArg DFunLike.coe (congrArg Subtype.val h)) i))
      right_inv := fun ⟨⟨T', hT'⟩, hD⟩ ↦ by
        dsimp only
        have h := (Order.equivLinearExtensionDescentSetOfOrderIso e hω₁ hω₂ D).right_inv
          ⟨T', hT', hD⟩
        exact Subtype.ext (Subtype.ext
          (Equiv.ext fun i ↦ congrFun (congrArg DFunLike.coe (congrArg Subtype.val h)) i)) }
  (Equiv.sigmaFiberEquiv f₁).symm.trans
    ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv f₂))

@[simp]
private lemma descentSet_equivLinearExtensionOfOrderIso {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] {n : ℕ} {ω₁ : P ≃ Fin n} {ω₂ : Q ≃ Fin n} (e : P ≃o Q)
    (hω₁ : IsNaturalLabeling ω₁) (hω₂ : IsNaturalLabeling ω₂)
    (T : {T : Fin n ≃ P // T.IsLinearExtension}) :
    Equiv.Perm.descentSet (((equivLinearExtensionOfOrderIso e hω₁ hω₂ T).1).trans ω₂) =
      Equiv.Perm.descentSet (T.1.trans ω₁) := by
  let U := Order.equivLinearExtensionDescentSetOfOrderIso e hω₁ hω₂
    (Equiv.Perm.descentSet (T.1.trans ω₁)) ⟨T.1, T.2, rfl⟩
  exact U.2.2

private lemma rowMajorLabeling_lt_of_toLex_lt {μ : YoungDiagram} {c d : ↥μ.cells}
    (h : toLex c.1 < toLex d.1) : rowMajorLabeling μ c < rowMajorLabeling μ d := by
  rcases Prod.Lex.lt_iff.mp h with h1 | ⟨h1, h2⟩
  · exact Fin.lt_def.mpr (by
      simpa [rowMajorLabeling_apply_val] using
        YoungDiagram.readingIndex_lt_readingIndex_of_fst_lt c.2 h1)
  · exact Fin.lt_def.mpr (by
      simpa [rowMajorLabeling_apply_val] using
        YoungDiagram.readingIndex_lt_readingIndex_of_snd_lt h1 h2)

/-- On any Young diagram $\mu$, `rowMajorLabeling μ` compares cells in exact lexicographic order
`ℕ ×ₗ ℕ`. -/
theorem rowMajorLabeling_lt_iff_toLex_lt {μ : YoungDiagram} (c d : ↥μ.cells) :
    rowMajorLabeling μ c < rowMajorLabeling μ d ↔ toLex c.1 < toLex d.1 := by
  refine ⟨fun h ↦ ?_, rowMajorLabeling_lt_of_toLex_lt⟩
  rcases lt_trichotomy (toLex c.1) (toLex d.1) with hlt | heq | hgt
  · exact hlt
  · exact False.elim ((lt_irrefl _) (Subtype.ext (toLex.injective heq) ▸ h))
  · exact False.elim ((lt_irrefl _) (h.trans (rowMajorLabeling_lt_of_toLex_lt hgt)))

/-- Lexicographic (row-major) natural labeling of any finite cell subset $A \subseteq \mathbb{N}
\times \mathbb{N}$. -/
noncomputable def cellLexLabeling (A : Finset (ℕ × ℕ)) : ↥A ≃ Fin A.card :=
  let B : Finset (ℕ ×ₗ ℕ) := A.map toLex.toEmbedding
  have hB : B.card = A.card := Finset.card_map _
  { toFun := fun x ↦ (B.orderIsoOfFin hB).symm ⟨toLex x.1, Finset.mem_map_of_mem _ x.2⟩
    invFun := fun i ↦
      let y := B.orderIsoOfFin hB i
      ⟨ofLex y.1, by
        rcases Finset.mem_map.mp y.2 with ⟨c, hc, heq⟩
        simpa [← heq] using hc⟩
    left_inv := fun x ↦ by simp
    right_inv := fun i ↦ by
      dsimp only
      let y := B.orderIsoOfFin hB i
      have hy : ofLex y.1 ∈ A := by
        rcases Finset.mem_map.mp y.2 with ⟨c, hc, heq⟩
        simpa [← heq] using hc
      have hsub : (⟨toLex (ofLex y.1), Finset.mem_map_of_mem toLex.toEmbedding hy⟩ : ↥B) = y :=
        Subtype.ext rfl
      exact (congrArg (B.orderIsoOfFin hB).symm hsub).trans
        ((B.orderIsoOfFin hB).symm_apply_apply i) }

theorem cellLexLabeling_lt_iff {A : Finset (ℕ × ℕ)} (x y : ↥A) :
    cellLexLabeling A x < cellLexLabeling A y ↔ toLex x.1 < toLex y.1 := by
  let B : Finset (ℕ ×ₗ ℕ) := A.map toLex.toEmbedding
  have hB : B.card = A.card := Finset.card_map _
  change (B.orderIsoOfFin hB).symm ⟨toLex x.1, _⟩ < (B.orderIsoOfFin hB).symm ⟨toLex y.1, _⟩ ↔ _
  rw [OrderIso.lt_iff_lt]
  exact Iff.rfl

theorem isNaturalLabeling_cellLexLabeling (A : Finset (ℕ × ℕ)) :
    IsNaturalLabeling (cellLexLabeling A) := by
  intro x y hxy
  rw [cellLexLabeling_lt_iff, Prod.Lex.lt_iff]
  have hle : x.1 ≤ y.1 := hxy.le
  rcases lt_or_eq_of_le (show x.1.1 ≤ y.1.1 from hle.1) with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, lt_of_le_of_ne hle.2 fun h2 ↦ hxy.ne (Subtype.ext (Prod.ext h1 h2))⟩

/-! ### Skew-slice decomposition of `SetValuedSYTTriple` -/

/-- A weakly increasing chain $\lambda_1 \le \dots \le \lambda_k \le \mu$ of nonempty subshapes
of a Young diagram $\mu$. -/
@[ext]
structure SubshapeChain (μ : YoungDiagram) (k : ℕ) where
  /-- The $k$ subshapes $\lambda_1 \le \dots \le \lambda_k$. -/
  subshapes : Fin k → YoungDiagram
  /-- Each $\lambda_i$ is nonempty. -/
  pos : ∀ i : Fin k, 0 < (subshapes i).card
  /-- Each $\lambda_i$ is contained in $\mu$. -/
  le : ∀ i : Fin k, subshapes i ≤ μ
  /-- The chain is weakly increasing. -/
  mono : Monotone subshapes

namespace SubshapeChain

/-- Lower boundary $\lambda_{r-1}$ (with $\lambda_0 = \bot$) of the $r$-th skew slice. -/
def lower {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k) (r : Fin (k + 1)) : YoungDiagram :=
  if h : r.val = 0 then ⊥ else C.subshapes ⟨r.val - 1, by omega⟩

/-- Upper boundary $\lambda_r$ (with $\lambda_{k+1} = \mu$) of the $r$-th skew slice. -/
def upper {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k) (r : Fin (k + 1)) : YoungDiagram :=
  if h : r.val < k then C.subshapes ⟨r.val, h⟩ else μ

lemma lower_le_upper {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k) (r : Fin (k + 1)) :
    C.lower r ≤ C.upper r := by
  simp only [lower, upper]
  split_ifs with h0 hk
  · exact bot_le
  · exact bot_le
  · exact C.mono (Fin.mk_le_mk.mpr (by omega))
  · exact C.le ⟨r.val - 1, by omega⟩

lemma upper_le {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k) (r : Fin (k + 1)) :
    C.upper r ≤ μ := by
  simp only [upper]
  split_ifs with hk <;> [exact C.le ⟨r.val, hk⟩; exact le_rfl]

/-- The $r$-th skew cell slice $\lambda_r \setminus \lambda_{r-1}$. -/
def slice {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k) (r : Fin (k + 1)) :
    Finset (ℕ × ℕ) :=
  (C.upper r).cells \ (C.lower r).cells

lemma card_slice {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k) (r : Fin (k + 1)) :
    (C.slice r).card = (C.upper r).card - (C.lower r).card :=
  Finset.card_sdiff_of_subset (C.lower_le_upper r)

/-- Conjugate subshape chain $\lambda_1' \le \dots \le \lambda_k' \le \mu'$. -/
def transpose {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k) :
    SubshapeChain μ.transpose k where
  subshapes i := (C.subshapes i).transpose
  pos i := by rw [YoungDiagram.card_transpose]; exact C.pos i
  le i := YoungDiagram.transpose_mono (C.le i)
  mono _ _ hij := YoungDiagram.transpose_mono (C.mono hij)

@[simp]
lemma card_transpose_lower {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k) (r : Fin (k + 1)) :
    (C.transpose.lower r).card = (C.lower r).card := by
  simp only [lower, transpose]; split_ifs <;> simp [YoungDiagram.card_transpose]

@[simp]
lemma card_transpose_upper {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k) (r : Fin (k + 1)) :
    (C.transpose.upper r).card = (C.upper r).card := by
  simp only [upper, transpose]; split_ifs <;> simp [YoungDiagram.card_transpose]

@[simp]
lemma card_transpose_slice {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k) (r : Fin (k + 1)) :
    (C.transpose.slice r).card = (C.slice r).card := by
  rw [card_slice, card_slice, card_transpose_upper, card_transpose_lower]

/-- Involution equivalence `SubshapeChain μ k ≃ SubshapeChain μ.transpose k`. -/
def transposeEquiv (μ : YoungDiagram) (k : ℕ) :
    SubshapeChain μ k ≃ SubshapeChain μ.transpose k where
  toFun := transpose
  invFun C' :=
    { subshapes := fun i ↦ (C'.subshapes i).transpose
      pos := fun i ↦ by rw [YoungDiagram.card_transpose]; exact C'.pos i
      le := fun i ↦ by
        simpa [YoungDiagram.transpose_transpose] using YoungDiagram.transpose_mono (C'.le i)
      mono := fun _ _ hij ↦ YoungDiagram.transpose_mono (C'.mono hij) }
  left_inv C := by ext i : 2; simp [transpose]
  right_inv C' := by ext i : 2; simp [transpose]

/-- Block index $r \in \mathrm{Fin}(k + 1)$ of a cell $c \in \mu$, counting $i$ with
$c \notin \lambda_i$. -/
noncomputable def cellBlock {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k) (c : ↥μ.cells) :
    Fin (k + 1) := by
  classical
  exact ⟨(Finset.univ.filter fun i : Fin k ↦ c.1 ∉ C.subshapes i).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))⟩

lemma mem_slice_cellBlock {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k) (c : ↥μ.cells) :
    c.1 ∈ C.slice (C.cellBlock c) := by
  classical
  let m := (Finset.univ.filter fun i : Fin k ↦ c.1 ∉ C.subshapes i).card
  have hcell_val : (C.cellBlock c).val = m := rfl
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · simp only [upper, hcell_val]; split_ifs with hmk
    · by_contra hnot
      let mFin : Fin k := ⟨m, hmk⟩
      have hsub : insert mFin (Finset.univ.filter (· < mFin)) ⊆
          Finset.univ.filter fun i : Fin k ↦ c.1 ∉ C.subshapes i := fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun hc ↦ hnot (C.mono (Finset.mem_filter.mp hi').2.le hc)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp),
        SetValuedLinearExtension.card_univ_filter_lt_fin mFin] at hle
      change m + 1 ≤ m at hle; omega
    · exact c.2
  · simp only [lower, hcell_val]; split_ifs with hm0
    · simp
    · intro hmem
      let prev : Fin k := ⟨m - 1, by
        have : m ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k); omega⟩
      have hsub : (Finset.univ.filter fun i : Fin k ↦ c.1 ∉ C.subshapes i) ⊆
          Finset.univ.filter (· < prev) := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge fun hge ↦
          (Finset.mem_filter.mp hi).2 (C.mono hge hmem)⟩
      have hle := (Finset.card_le_card hsub).trans_eq
        (SetValuedLinearExtension.card_univ_filter_lt_fin prev)
      change m ≤ m - 1 at hle; omega

lemma disjoint_slice {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k)
    {r₁ r₂ : Fin (k + 1)} (hne : r₁ ≠ r₂) : Disjoint (C.slice r₁) (C.slice r₂) := by
  have haux : ∀ {a b : Fin (k + 1)}, a < b → C.upper a ≤ C.lower b := fun {a b} hab ↦ by
    have hak : a.val < k := lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)
    have hb0 : ¬ b.val = 0 := by have : a.val < b.val := hab; omega
    simp only [upper, hak, lower, hb0, ↓reduceDIte]
    exact C.mono (Fin.mk_le_mk.mpr (by have : a.val < b.val := hab; omega))
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact (Finset.mem_sdiff.mp hx₂).2 (haux hlt (Finset.mem_sdiff.mp hx₁).1)
  · exact hne rfl
  · exact (Finset.mem_sdiff.mp hx₁).2 (haux hgt (Finset.mem_sdiff.mp hx₂).1)

lemma mem_slice_iff {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k) (c : ↥μ.cells)
    (r : Fin (k + 1)) : c.1 ∈ C.slice r ↔ C.cellBlock c = r :=
  ⟨fun h ↦ by_contra fun hne ↦
      Finset.disjoint_left.mp (C.disjoint_slice hne) (C.mem_slice_cellBlock c) h,
   fun h ↦ h ▸ C.mem_slice_cellBlock c⟩

/-- Block index $r \in \mathrm{Fin}(k + 1)$ of a value $v \in \mathbb{N}$, counting $i$ with
$|\lambda_i| \le v$. -/
def valBlock {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k) (v : ℕ) : Fin (k + 1) :=
  ⟨(Finset.univ.filter fun i : Fin k ↦ (C.subshapes i).card ≤ v).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))⟩

lemma val_mem_block_valBlock {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k) (v : Fin μ.card) :
    (C.lower (C.valBlock v.val)).card ≤ v.val ∧ v.val < (C.upper (C.valBlock v.val)).card := by
  let m := (Finset.univ.filter fun i : Fin k ↦ (C.subshapes i).card ≤ v.val).card
  have hval : (C.valBlock v.val).val = m := rfl
  refine ⟨?_, ?_⟩
  · simp only [lower, hval]; split_ifs with hm0
    · exact Nat.zero_le _
    · by_contra hgt
      let prev : Fin k := ⟨m - 1, by
        have : m ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k); omega⟩
      have hsub : (Finset.univ.filter fun i : Fin k ↦ (C.subshapes i).card ≤ v.val) ⊆
          Finset.univ.filter (· < prev) := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge fun hge ↦
          not_lt_of_ge ((Finset.card_le_card (C.mono hge)).trans (Finset.mem_filter.mp hi).2)
            (Nat.lt_of_not_le hgt)⟩
      have hle := (Finset.card_le_card hsub).trans_eq
        (SetValuedLinearExtension.card_univ_filter_lt_fin prev)
      change m ≤ m - 1 at hle; omega
  · simp only [upper, hval]; split_ifs with hmk
    · by_contra hge
      let mFin : Fin k := ⟨m, hmk⟩
      have hsub : insert mFin (Finset.univ.filter (· < mFin)) ⊆
          Finset.univ.filter fun i : Fin k ↦ (C.subshapes i).card ≤ v.val := fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hge⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.card_le_card (C.mono (Finset.mem_filter.mp hi').2.le)).trans (le_of_not_gt hge)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp),
        SetValuedLinearExtension.card_univ_filter_lt_fin mFin] at hle
      change m + 1 ≤ m at hle; omega
    · exact v.isLt

lemma val_mem_block_iff {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k) (v : Fin μ.card)
    (r : Fin (k + 1)) :
    ((C.lower r).card ≤ v.val ∧ v.val < (C.upper r).card) ↔ C.valBlock v.val = r := by
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun h ↦ h ▸ C.val_mem_block_valBlock v⟩
  have ⟨hlo₀, hhi₀⟩ := C.val_mem_block_valBlock v
  rcases lt_trichotomy (C.valBlock v.val) r with hlt | heq | hgt
  · have hle : (C.upper (C.valBlock v.val)).card ≤ (C.lower r).card := by
      have hak : (C.valBlock v.val).val < k := lt_of_lt_of_le hlt (Nat.le_of_lt_succ r.isLt)
      have hr0 : ¬ r.val = 0 := by have : (C.valBlock v.val).val < r.val := hlt; omega
      simp only [upper, hak, lower, hr0, ↓reduceDIte]
      exact Finset.card_le_card (C.mono (Fin.mk_le_mk.mpr (by
        have : (C.valBlock v.val).val < r.val := hlt; omega)))
    omega
  · exact heq
  · have hle : (C.upper r).card ≤ (C.lower (C.valBlock v.val)).card := by
      have hak : r.val < k := lt_of_lt_of_le hgt (Nat.le_of_lt_succ (C.valBlock v.val).isLt)
      have hb0 : ¬ (C.valBlock v.val).val = 0 := by
        have : r.val < (C.valBlock v.val).val := hgt; omega
      simp only [upper, hak, lower, hb0, ↓reduceDIte]
      exact Finset.card_le_card (C.mono (Fin.mk_le_mk.mpr (by
        have : r.val < (C.valBlock v.val).val := hgt; omega)))
    omega

lemma cellBlock_eq_valBlock_of_compat {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k)
    (T : StandardYoungTableau μ)
    (hcompat : ∀ i : Fin k, C.subshapes i = initialSubshape T (C.subshapes i).card)
    (c : ↥μ.cells) : C.cellBlock c = C.valBlock (T c).val := by
  classical
  ext; dsimp only [cellBlock, valBlock]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hmem : c.1 ∈ C.subshapes i ↔ (T c).val < (C.subshapes i).card := by
    conv_lhs => rw [hcompat i]
    exact mem_initialSubshape T (C.subshapes i).card c.2
  rw [hmem, not_lt]

private lemma slice_apply_val_congr {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k)
    (L : ∀ r : Fin (k + 1), {L : Fin (C.slice r).card ≃ ↥(C.slice r) // L.IsLinearExtension})
    {r₁ r₂ : Fin (k + 1)} (hr : r₁ = r₂) (u₁ : Fin (C.slice r₁).card) (u₂ : Fin (C.slice r₂).card)
    (hu : u₁.val = u₂.val) : ((L r₁).1 u₁).1 = ((L r₂).1 u₂).1 := by
  subst hr; congr 2; exact Fin.ext hu

private lemma slice_symm_val_congr {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k)
    (L : ∀ r : Fin (k + 1), {L : Fin (C.slice r).card ≃ ↥(C.slice r) // L.IsLinearExtension})
    {r₁ r₂ : Fin (k + 1)} (hr : r₁ = r₂) (x₁ : ↥(C.slice r₁)) (x₂ : ↥(C.slice r₂))
    (hx : x₁.1 = x₂.1) : ((L r₁).1.symm x₁).val = ((L r₂).1.symm x₂).val := by
  subst hr; congr 2; exact Subtype.ext hx

/-- Slice linear extensions associated to a `StandardYoungTableau μ` compatible with a subshape
chain `C`. -/
noncomputable def compatibleBaseEquivSlices {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k) :
    {T : StandardYoungTableau μ //
      ∀ i : Fin k, C.subshapes i = initialSubshape T (C.subshapes i).card} ≃
    ∀ r : Fin (k + 1), {L : Fin (C.slice r).card ≃ ↥(C.slice r) // L.IsLinearExtension} where
  toFun := fun ⟨T, hcompat⟩ r ↦
    let hcard_r := C.card_slice r
    let hupper_le : (C.upper r).card ≤ μ.card := Finset.card_le_card (C.upper_le r)
    let L : Fin (C.slice r).card ≃ ↥(C.slice r) :=
      { toFun := fun u ↦
          let v : Fin μ.card := ⟨(C.lower r).card + u.val, by have := u.isLt; omega⟩
          have hv_r : C.valBlock v.val = r := (C.val_mem_block_iff v r).mp ⟨by
            dsimp [v]; omega, by dsimp [v]; have := u.isLt; omega⟩
          let c := T.toTableau.symm v
          ⟨c.1, (C.mem_slice_iff c r).mpr (by
            rw [C.cellBlock_eq_valBlock_of_compat T hcompat c]
            change C.valBlock (T.toTableau (T.toTableau.symm v)).val = r
            rw [Equiv.apply_symm_apply]; exact hv_r)⟩
        invFun := fun x ↦
          let c : ↥μ.cells := ⟨x.1, C.upper_le r (Finset.mem_sdiff.mp x.2).1⟩
          have hb : (C.lower r).card ≤ (T c).val ∧ (T c).val < (C.upper r).card :=
            (C.val_mem_block_iff (T c) r).mpr
              ((C.cellBlock_eq_valBlock_of_compat T hcompat c).symm.trans
                ((C.mem_slice_iff c r).mp x.2))
          ⟨(T c).val - (C.lower r).card, by omega⟩
        left_inv := fun u ↦ by
          ext; dsimp only
          change (T.toTableau (T.toTableau.symm ⟨(C.lower r).card + u.val, _⟩)).val -
            (C.lower r).card = u.val
          rw [Equiv.apply_symm_apply]; dsimp only; omega
        right_inv := fun x ↦ by
          let c : ↥μ.cells := ⟨x.1, C.upper_le r (Finset.mem_sdiff.mp x.2).1⟩
          have hb : (C.lower r).card ≤ (T c).val ∧ (T c).val < (C.upper r).card :=
            (C.val_mem_block_iff (T c) r).mpr
              ((C.cellBlock_eq_valBlock_of_compat T hcompat c).symm.trans
                ((C.mem_slice_iff c r).mp x.2))
          ext : 1; dsimp only
          have hfin : (⟨(C.lower r).card + ((T c).val - (C.lower r).card),
              by omega⟩ : Fin μ.card) = T.toTableau c := Fin.ext (by
            change (C.lower r).card + ((T c).val - (C.lower r).card) = (T c).val; omega)
          change (T.toTableau.symm ⟨(C.lower r).card + ((T c).val - (C.lower r).card), _⟩).1 = x.1
          rw [hfin, Equiv.symm_apply_apply] }
    ⟨L, Equiv.isLinearExtension_iff_strictMono_symm.mpr fun x y hxy ↦ by
      let cx : ↥μ.cells := ⟨x.1, C.upper_le r (Finset.mem_sdiff.mp x.2).1⟩
      let cy : ↥μ.cells := ⟨y.1, C.upper_le r (Finset.mem_sdiff.mp y.2).1⟩
      have hcxy : cx < cy := lt_of_le_of_ne hxy.le fun h ↦ by
        have hval : x.1 = y.1 := congrArg (fun z : ↥μ.cells ↦ z.1) h
        exact hxy.ne (Subtype.ext hval)
      have hTlt : (T cx).val < (T cy).val := by
        have h := (SetValuedSYT.standard_to_isLinearExtension T).symm_lt_of_lt hcxy
        change (((finCongr (SetValuedSYT.card_cells_eq μ)).trans T.toTableau.symm).symm cx) <
          (((finCongr (SetValuedSYT.card_cells_eq μ)).trans T.toTableau.symm).symm cy) at h
        simpa only [Equiv.symm_trans_apply, Equiv.symm_symm, finCongr_symm, finCongr_apply,
          Fin.val_cast, StandardYoungTableau.toTableau_apply] using Fin.lt_def.mp h
      have hbx := (C.val_mem_block_iff (T cx) r).mpr
        ((C.cellBlock_eq_valBlock_of_compat T hcompat cx).symm.trans
          ((C.mem_slice_iff cx r).mp x.2))
      have hby := (C.val_mem_block_iff (T cy) r).mpr
        ((C.cellBlock_eq_valBlock_of_compat T hcompat cy).symm.trans
          ((C.mem_slice_iff cy r).mp y.2))
      apply Fin.lt_def.mpr
      change (T cx).val - (C.lower r).card < (T cy).val - (C.lower r).card
      omega⟩
  invFun := fun L ↦
    let tab : ↥μ.cells ≃ Fin μ.card :=
      { toFun := fun c ↦
          have hup : (C.upper (C.cellBlock c)).card ≤ μ.card :=
            Finset.card_le_card (C.upper_le (C.cellBlock c))
          have hcs := C.card_slice (C.cellBlock c)
          ⟨(C.lower (C.cellBlock c)).card +
            ((L (C.cellBlock c)).1.symm ⟨c.1, C.mem_slice_cellBlock c⟩).val, by
            have := ((L (C.cellBlock c)).1.symm ⟨c.1, C.mem_slice_cellBlock c⟩).isLt; omega⟩
        invFun := fun v ↦
          have hb := C.val_mem_block_valBlock v
          have hcs := C.card_slice (C.valBlock v.val)
          let x := (L (C.valBlock v.val)).1
            ⟨v.val - (C.lower (C.valBlock v.val)).card, by omega⟩
          ⟨x.1, C.upper_le (C.valBlock v.val) (Finset.mem_sdiff.mp x.2).1⟩
        left_inv := fun c ↦ by
          have hup : (C.upper (C.cellBlock c)).card ≤ μ.card :=
            Finset.card_le_card (C.upper_le (C.cellBlock c))
          have hcs := C.card_slice (C.cellBlock c)
          let x : ↥(C.slice (C.cellBlock c)) := ⟨c.1, C.mem_slice_cellBlock c⟩
          let v : Fin μ.card := ⟨(C.lower (C.cellBlock c)).card +
            ((L (C.cellBlock c)).1.symm x).val, by
            have := ((L (C.cellBlock c)).1.symm x).isLt; omega⟩
          have hvr : C.valBlock v.val = C.cellBlock c :=
            (C.val_mem_block_iff v (C.cellBlock c)).mp ⟨by dsimp [v]; omega,
              by dsimp [v]; have := ((L (C.cellBlock c)).1.symm x).isLt; omega⟩
          ext : 1; dsimp only
          refine (slice_apply_val_congr C L hvr
            ⟨v.val - (C.lower (C.valBlock v.val)).card, by
              have hb := C.val_mem_block_valBlock v
              have := C.card_slice (C.valBlock v.val); omega⟩
            ((L (C.cellBlock c)).1.symm x) ?_).trans ?_
          · dsimp only; rw [hvr]; dsimp [v]; omega
          · rw [Equiv.apply_symm_apply]
        right_inv := fun v ↦ by
          have hb := C.val_mem_block_valBlock v
          have hcs := C.card_slice (C.valBlock v.val)
          let u : Fin (C.slice (C.valBlock v.val)).card :=
            ⟨v.val - (C.lower (C.valBlock v.val)).card, by omega⟩
          let x := (L (C.valBlock v.val)).1 u
          let c : ↥μ.cells := ⟨x.1, C.upper_le (C.valBlock v.val) (Finset.mem_sdiff.mp x.2).1⟩
          have hcr : C.cellBlock c = C.valBlock v.val := (C.mem_slice_iff c _).mp x.2
          ext; dsimp only
          have hs := slice_symm_val_congr C L hcr ⟨c.1, C.mem_slice_cellBlock c⟩ x rfl
          have hlow : (C.lower (C.cellBlock c)).card = (C.lower (C.valBlock v.val)).card := by
            rw [hcr]
          rw [hlow, hs, Equiv.symm_apply_apply]; dsimp [u]; omega }
    have htab_val : ∀ z : ↥μ.cells, (tab z).val =
        (C.lower (C.cellBlock z)).card +
          ((L (C.cellBlock z)).1.symm ⟨z.1, C.mem_slice_cellBlock z⟩).val := fun _ ↦ rfl
    have hstrict : StrictMono tab := fun c d hcd ↦ by
      classical
      have hcb_le : C.cellBlock c ≤ C.cellBlock d := Fin.le_def.mpr
        (Finset.card_le_card
          (s := Finset.univ.filter fun i : Fin k ↦ c.1 ∉ C.subshapes i)
          (t := Finset.univ.filter fun i : Fin k ↦ d.1 ∉ C.subshapes i)
          fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hd ↦ by
            have hi' : c.1 ∉ C.subshapes i := (Finset.mem_filter.mp hi).2
            exact hi' ((C.subshapes i).isLowerSet hcd.le hd)⟩)
      rcases eq_or_lt_of_le hcb_le with heq | hlt
      · apply Fin.lt_def.mpr
        rw [htab_val, htab_val]
        have hc_in_d : c.1 ∈ C.slice (C.cellBlock d) := (C.mem_slice_iff c _).mpr heq
        have hs := slice_symm_val_congr C L heq
          ⟨c.1, C.mem_slice_cellBlock c⟩ ⟨c.1, hc_in_d⟩ rfl
        have hlt_r : ((L (C.cellBlock d)).1.symm ⟨c.1, hc_in_d⟩).val <
            ((L (C.cellBlock d)).1.symm ⟨d.1, C.mem_slice_cellBlock d⟩).val :=
          Fin.lt_def.mp ((L (C.cellBlock d)).2.symm_lt_of_lt (lt_of_le_of_ne hcd.le fun h ↦ by
            have hval : c.1 = d.1 := congrArg (fun z : ↥(C.slice (C.cellBlock d)) ↦ z.1) h
            exact hcd.ne (Subtype.ext hval)))
        have hlow : (C.lower (C.cellBlock c)).card = (C.lower (C.cellBlock d)).card := by
          rw [heq]
        rw [hlow, hs]; omega
      · apply Fin.lt_def.mpr
        rw [htab_val, htab_val]
        have hle_ul : (C.upper (C.cellBlock c)).card ≤ (C.lower (C.cellBlock d)).card := by
          have hak : (C.cellBlock c).val < k :=
            lt_of_lt_of_le hlt (Nat.le_of_lt_succ (C.cellBlock d).isLt)
          have hb0 : ¬ (C.cellBlock d).val = 0 := by
            have : (C.cellBlock c).val < (C.cellBlock d).val := hlt; omega
          simp only [upper, hak, lower, hb0, ↓reduceDIte]
          exact Finset.card_le_card (C.mono (Fin.mk_le_mk.mpr (by
            have : (C.cellBlock c).val < (C.cellBlock d).val := hlt; omega)))
        have hcs := C.card_slice (C.cellBlock c)
        have hlt_c := ((L (C.cellBlock c)).1.symm ⟨c.1, C.mem_slice_cellBlock c⟩).isLt
        omega
    let T : StandardYoungTableau μ :=
      { toTableau := tab
        row_strict' := fun {i j₁ j₂} hj hc ↦ hstrict (SetValuedSYT.cell_lt_iff_ne_and_le.mpr
          ⟨fun h ↦ hj.ne (congrArg (fun x ↦ x.1.2) h), le_rfl, hj.le⟩)
        col_strict' := fun {i₁ i₂ j} hi hc ↦ hstrict (SetValuedSYT.cell_lt_iff_ne_and_le.mpr
          ⟨fun h ↦ hi.ne (congrArg (fun x ↦ x.1.1) h), hi.le, le_rfl⟩) }
    ⟨T, fun i ↦ by
      classical
      ext c
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells]
      refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
      · have hcm : c ∈ μ := C.le i hc
        rw [mem_initialSubshape T (C.subshapes i).card hcm]
        let cm : ↥μ.cells := ⟨c, hcm⟩
        have hcb : (C.cellBlock cm).val ≤ i.val := by
          have hsub : (Finset.univ.filter fun j : Fin k ↦ c ∉ C.subshapes j) ⊆
              Finset.univ.filter (· < i) := fun j hj ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge fun hij ↦
              (Finset.mem_filter.mp hj).2 (C.mono hij hc)⟩
          exact (Finset.card_le_card hsub).trans_eq
            (SetValuedLinearExtension.card_univ_filter_lt_fin i)
        have hup_le : (C.upper (C.cellBlock cm)).card ≤ (C.subshapes i).card := by
          have hlt_k : (C.cellBlock cm).val < k := lt_of_le_of_lt hcb i.isLt
          simp only [upper, hlt_k, ↓reduceDIte]
          exact Finset.card_le_card (C.mono (Fin.mk_le_mk.mpr hcb))
        have hcs := C.card_slice (C.cellBlock cm)
        have hlt_u := ((L (C.cellBlock cm)).1.symm ⟨cm.1, C.mem_slice_cellBlock cm⟩).isLt
        change (tab cm).val < (C.subshapes i).card
        rw [htab_val]; omega
      · have hcm : c ∈ μ := initialSubshape_le T (C.subshapes i).card hc
        let cm : ↥μ.cells := ⟨c, hcm⟩
        have hlt_t : (tab cm).val < (C.subshapes i).card :=
          (mem_initialSubshape T (C.subshapes i).card hcm).mp hc
        by_contra hnot
        have hcb : i.val + 1 ≤ (C.cellBlock cm).val := by
          have hsub : insert i (Finset.univ.filter (· < i)) ⊆
              Finset.univ.filter fun j : Fin k ↦ c ∉ C.subshapes j := fun j hj ↦ by
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun hmem ↦ hnot (C.mono (Finset.mem_filter.mp hj').2.le hmem)⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp),
            SetValuedLinearExtension.card_univ_filter_lt_fin i] at hle
          exact hle
        have hlo_ge : (C.subshapes i).card ≤ (C.lower (C.cellBlock cm)).card := by
          have hnz : ¬ (C.cellBlock cm).val = 0 := by omega
          simp only [lower, hnz, ↓reduceDIte]
          exact Finset.card_le_card (C.mono (Fin.mk_le_mk.mpr (by omega)))
        rw [htab_val] at hlt_t; omega⟩
  left_inv := fun ⟨T, hcompat⟩ ↦ by
    refine Subtype.ext ?_
    ext c
    have hb : (C.lower (C.cellBlock c)).card ≤ (T c).val ∧
        (T c).val < (C.upper (C.cellBlock c)).card :=
      (C.val_mem_block_iff (T c) (C.cellBlock c)).mpr
        (C.cellBlock_eq_valBlock_of_compat T hcompat c).symm
    change (C.lower (C.cellBlock c)).card + ((T c).val - (C.lower (C.cellBlock c)).card) = (T c).val
    omega
  right_inv := fun L ↦ by
    funext r
    refine Subtype.ext (Equiv.ext fun u ↦ Subtype.ext ?_)
    have hup : (C.upper r).card ≤ μ.card := Finset.card_le_card (C.upper_le r)
    have hcs := C.card_slice r
    let v : Fin μ.card := ⟨(C.lower r).card + u.val, by have := u.isLt; omega⟩
    have hvr : C.valBlock v.val = r := (C.val_mem_block_iff v r).mp ⟨by
      dsimp [v]; omega, by dsimp [v]; have := u.isLt; omega⟩
    change ((L (C.valBlock v.val)).1 ⟨v.val - (C.lower (C.valBlock v.val)).card, _⟩).1 =
      ((L r).1 u).1
    exact slice_apply_val_congr C L hvr _ u (by dsimp only; rw [hvr]; dsimp [v]; omega)

lemma compatibleBase_symm_cell_eq {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k)
    (T : {T : StandardYoungTableau μ //
      ∀ i : Fin k, C.subshapes i = initialSubshape T (C.subshapes i).card})
    (v : Fin μ.card) :
    (T.1.toTableau.symm v).1 =
      (((compatibleBaseEquivSlices C T) (C.valBlock v.val)).1
        ⟨v.val - (C.lower (C.valBlock v.val)).card, by
          have hb := C.val_mem_block_valBlock v
          have := C.card_slice (C.valBlock v.val); omega⟩).1 := by
  have hb := C.val_mem_block_valBlock v
  change (T.1.toTableau.symm v).1 =
    (T.1.toTableau.symm ⟨(C.lower (C.valBlock v.val)).card +
      (v.val - (C.lower (C.valBlock v.val)).card), _⟩).1
  congr 2; ext; dsimp only; omega

lemma mem_descentSet_compatibleBase_iff {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k)
    (T : {T : StandardYoungTableau μ //
      ∀ i : Fin k, C.subshapes i = initialSubshape T (C.subshapes i).card})
    {v : Fin μ.card} (hv_thr : ∀ i : Fin k, (C.subshapes i).card ≠ v.val + 1) :
    v ∈ Equiv.Perm.descentSet (T.1.toTableau.symm.trans (rowMajorLabeling μ)) ↔
      ∃ h : v.val + 1 < (C.upper (C.valBlock v.val)).card,
        (⟨v.val - (C.lower (C.valBlock v.val)).card, by
            have hb := C.val_mem_block_valBlock v; rw [C.card_slice]; omega⟩ :
          Fin (C.slice (C.valBlock v.val)).card) ∈
          Equiv.Perm.descentSet
            (((compatibleBaseEquivSlices C T) (C.valBlock v.val)).1.trans
              (cellLexLabeling (C.slice (C.valBlock v.val)))) := by
  have hb := C.val_mem_block_valBlock v
  have hcs := C.card_slice (C.valBlock v.val)
  rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
  refine ⟨fun ⟨hv_lt, hω_lt⟩ ↦ ?_, fun ⟨hv_up, huD⟩ ↦ ?_⟩
  · have hv_up : v.val + 1 < (C.upper (C.valBlock v.val)).card := by
      simp only [upper] at hb ⊢; split_ifs with hrk
      · simp only [hrk, ↓reduceDIte] at hb
        have hne := hv_thr ⟨(C.valBlock v.val).val, hrk⟩; omega
      · exact hv_lt
    refine ⟨hv_up, ?_⟩
    rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
    refine ⟨by dsimp only; omega, ?_⟩
    let v1 : Fin μ.card := ⟨v.val + 1, hv_lt⟩
    have hv1_r : C.valBlock v1.val = C.valBlock v.val :=
      (C.val_mem_block_iff v1 (C.valBlock v.val)).mp ⟨by dsimp [v1]; omega, hv_up⟩
    rw [Equiv.trans_apply, Equiv.trans_apply, cellLexLabeling_lt_iff]
    have hlex : toLex (T.1.toTableau.symm v1).1 < toLex (T.1.toTableau.symm v).1 :=
      (rowMajorLabeling_lt_iff_toLex_lt _ _).mp hω_lt
    rw [C.compatibleBase_symm_cell_eq T v, C.compatibleBase_symm_cell_eq T v1] at hlex
    have heq1 := slice_apply_val_congr C (compatibleBaseEquivSlices C T) hv1_r
      ⟨v1.val - (C.lower (C.valBlock v1.val)).card, by
        have := C.val_mem_block_valBlock v1; have := C.card_slice (C.valBlock v1.val); omega⟩
      ⟨(v.val - (C.lower (C.valBlock v.val)).card) + 1, by omega⟩
      (by dsimp only; rw [hv1_r]; dsimp [v1]; omega)
    rw [heq1] at hlex; exact hlex
  · rcases (Equiv.Perm.isDescentAt_iff _ _).mp ((Equiv.Perm.mem_descentSet_iff _ _).mp huD) with
      ⟨hu_lt, hlex_lt⟩
    have hv_lt : v.val + 1 < μ.card :=
      lt_of_lt_of_le hv_up (Finset.card_le_card (C.upper_le (C.valBlock v.val)))
    refine ⟨hv_lt, ?_⟩
    let v1 : Fin μ.card := ⟨v.val + 1, hv_lt⟩
    have hv1_r : C.valBlock v1.val = C.valBlock v.val :=
      (C.val_mem_block_iff v1 (C.valBlock v.val)).mp ⟨by dsimp [v1]; omega, hv_up⟩
    rw [Equiv.trans_apply, Equiv.trans_apply, rowMajorLabeling_lt_iff_toLex_lt]
    rw [Equiv.trans_apply, Equiv.trans_apply, cellLexLabeling_lt_iff] at hlex_lt
    rw [C.compatibleBase_symm_cell_eq T v, C.compatibleBase_symm_cell_eq T v1]
    have heq1 := slice_apply_val_congr C (compatibleBaseEquivSlices C T) hv1_r
      ⟨v1.val - (C.lower (C.valBlock v1.val)).card, by
        have := C.val_mem_block_valBlock v1; have := C.card_slice (C.valBlock v1.val); omega⟩
      ⟨(v.val - (C.lower (C.valBlock v.val)).card) + 1, hu_lt⟩
      (by dsimp only; rw [hv1_r]; dsimp [v1]; omega)
    rw [heq1]; exact hlex_lt

end SubshapeChain

/-! ### Conjugation bijection and Theorem 22 -/

private def cornerTransposeEquiv (ν : YoungDiagram) :
    ↥(YoungDiagram.corners ν) ≃ ↥(YoungDiagram.corners ν.transpose) where
  toFun c := ⟨c.1.swap, YoungDiagram.mem_corners.mpr
    (YoungDiagram.isCorner_transpose.mpr (by simpa using YoungDiagram.mem_corners.mp c.2))⟩
  invFun c := ⟨c.1.swap, YoungDiagram.mem_corners.mpr
    (YoungDiagram.isCorner_transpose.mp (YoungDiagram.mem_corners.mp c.2))⟩
  left_inv c := Subtype.ext (Prod.swap_swap c.1)
  right_inv c := Subtype.ext (Prod.swap_swap c.1)

private lemma mem_transpose_upper_iff {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k)
    (r : Fin (k + 1)) (c : ℕ × ℕ) :
    c.swap ∈ (C.transpose.upper r).cells ↔ c ∈ (C.upper r).cells := by
  simp only [SubshapeChain.upper, SubshapeChain.transpose]
  split_ifs with hrk
  · rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_swap]
  · rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_swap]

private lemma mem_transpose_lower_iff {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k)
    (r : Fin (k + 1)) (c : ℕ × ℕ) :
    c.swap ∈ (C.transpose.lower r).cells ↔ c ∈ (C.lower r).cells := by
  simp only [SubshapeChain.lower, SubshapeChain.transpose]
  split_ifs with hr0
  · simp
  · rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_swap]

private def sliceTransposeOrderIso {μ : YoungDiagram} {k : ℕ} (C : SubshapeChain μ k)
    (r : Fin (k + 1)) : ↥(C.slice r) ≃o ↥(C.transpose.slice r) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1.swap, Finset.mem_sdiff.mpr
        ⟨(mem_transpose_upper_iff C r x.1).mpr (Finset.mem_sdiff.mp x.2).1,
         (mem_transpose_lower_iff C r x.1).not.mpr (Finset.mem_sdiff.mp x.2).2⟩⟩
      invFun := fun y ↦ ⟨y.1.swap, Finset.mem_sdiff.mpr
        ⟨(mem_transpose_upper_iff C r y.1.swap).mp (by simpa using (Finset.mem_sdiff.mp y.2).1),
         (mem_transpose_lower_iff C r y.1.swap).not.mp
           (by simpa using (Finset.mem_sdiff.mp y.2).2)⟩⟩
      left_inv := fun x ↦ Subtype.ext (Prod.swap_swap x.1)
      right_inv := fun y ↦ Subtype.ext (Prod.swap_swap y.1) }
  map_rel_iff' := by
    intro x y
    exact ⟨fun (h : x.1.swap ≤ y.1.swap) ↦ ⟨h.2, h.1⟩, fun (h : x.1 ≤ y.1) ↦ ⟨h.2, h.1⟩⟩

private lemma isNaturalLabeling_trans_finCongr {P : Type*} [PartialOrder P] {n m : ℕ}
    {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) (hnm : n = m) :
    IsNaturalLabeling (ω.trans (finCongr hnm)) :=
  fun _ _ hxy ↦ Fin.lt_def.mpr (Fin.lt_def.mp (hω hxy))

private noncomputable def sliceLinearExtensionTransposeEquiv {μ : YoungDiagram} {k : ℕ}
    (C : SubshapeChain μ k) (r : Fin (k + 1)) :
    {L : Fin (C.slice r).card ≃ ↥(C.slice r) // L.IsLinearExtension} ≃
      {L' : Fin (C.transpose.slice r).card ≃ ↥(C.transpose.slice r) // L'.IsLinearExtension} :=
  let hc : (C.slice r).card = (C.transpose.slice r).card := (C.card_transpose_slice r).symm
  (equivLinearExtensionOfOrderIso (sliceTransposeOrderIso C r)
      (isNaturalLabeling_cellLexLabeling (C.slice r))
      (isNaturalLabeling_trans_finCongr
        (isNaturalLabeling_cellLexLabeling (C.transpose.slice r)) hc.symm)).trans
    { toFun := fun L' ↦ ⟨(finCongr hc.symm).trans L'.1,
        Equiv.isLinearExtension_iff_strictMono_symm.mpr fun _x _y hxy ↦ Fin.lt_def.mpr
          (Fin.lt_def.mp (L'.2.symm_lt_of_lt hxy))⟩
      invFun := fun L' ↦ ⟨(finCongr hc).trans L'.1,
        Equiv.isLinearExtension_iff_strictMono_symm.mpr fun _x _y hxy ↦ Fin.lt_def.mpr
          (Fin.lt_def.mp (L'.2.symm_lt_of_lt hxy))⟩
      left_inv := fun L' ↦ Subtype.ext (Equiv.ext fun _i ↦ congrArg L'.1 (Fin.ext rfl))
      right_inv := fun L' ↦ Subtype.ext (Equiv.ext fun _i ↦ congrArg L'.1 (Fin.ext rfl)) }

private lemma sliceLinearExtensionTransposeEquiv_apply {μ : YoungDiagram} {k : ℕ}
    (C : SubshapeChain μ k) (r : Fin (k + 1))
    (L : {L : Fin (C.slice r).card ≃ ↥(C.slice r) // L.IsLinearExtension}) :
    (sliceLinearExtensionTransposeEquiv C r L).1 =
      (finCongr (C.card_transpose_slice r)).trans
        (equivLinearExtensionOfOrderIso (sliceTransposeOrderIso C r)
          (isNaturalLabeling_cellLexLabeling (C.slice r))
          (isNaturalLabeling_trans_finCongr
            (isNaturalLabeling_cellLexLabeling (C.transpose.slice r))
            (C.card_transpose_slice r)) L).1 :=
  rfl

private lemma mem_descentSet_sliceLinearExtensionTransposeEquiv {μ : YoungDiagram} {k : ℕ}
    (C : SubshapeChain μ k) (r : Fin (k + 1))
    (L : {L : Fin (C.slice r).card ≃ ↥(C.slice r) // L.IsLinearExtension})
    (u : Fin (C.slice r).card) :
    (finCongr (C.card_transpose_slice r).symm u) ∈
        Equiv.Perm.descentSet
          (((sliceLinearExtensionTransposeEquiv C r L).1).trans
            (cellLexLabeling (C.transpose.slice r))) ↔
      u ∈ Equiv.Perm.descentSet (L.1.trans (cellLexLabeling (C.slice r))) := by
  let hc : (C.slice r).card = (C.transpose.slice r).card := (C.card_transpose_slice r).symm
  let hω₂' := isNaturalLabeling_trans_finCongr
    (isNaturalLabeling_cellLexLabeling (C.transpose.slice r)) hc.symm
  let M := equivLinearExtensionOfOrderIso (sliceTransposeOrderIso C r)
    (isNaturalLabeling_cellLexLabeling (C.slice r)) hω₂' L
  have hdes := descentSet_equivLinearExtensionOfOrderIso (sliceTransposeOrderIso C r)
    (isNaturalLabeling_cellLexLabeling (C.slice r)) hω₂' L
  rw [sliceLinearExtensionTransposeEquiv_apply, ← hdes,
    Equiv.Perm.mem_descentSet_iff, Equiv.Perm.mem_descentSet_iff,
    Equiv.Perm.isDescentAt_iff, Equiv.Perm.isDescentAt_iff]
  dsimp only [Equiv.trans_apply]
  refine ⟨fun ⟨hlt, hcell⟩ ↦ ?_, fun ⟨hlt, hcell⟩ ↦ ?_⟩
  · have hlt' : u.val + 1 < (C.slice r).card := by
      have : (finCongr hc u).val = u.val := by simp only [finCongr_apply, Fin.val_cast]
      omega
    refine ⟨hlt', ?_⟩
    have hfin : finCongr hc.symm ⟨(finCongr hc u).val + 1, hlt⟩ = ⟨u.val + 1, hlt'⟩ :=
      Fin.ext (by simp only [finCongr_apply, Fin.val_cast])
    have hu_eq : finCongr hc.symm (finCongr hc u) = u :=
      Fin.ext (by simp only [finCongr_apply, Fin.val_cast])
    rw [hfin, hu_eq] at hcell
    exact Fin.lt_def.mpr (by
      simpa only [finCongr_apply, Fin.val_cast] using Fin.lt_def.mp hcell)
  · have hlt' : (finCongr hc u).val + 1 < (C.transpose.slice r).card := by
      have : (finCongr hc u).val = u.val := by simp only [finCongr_apply, Fin.val_cast]
      omega
    refine ⟨hlt', ?_⟩
    have hfin : finCongr hc.symm ⟨(finCongr hc u).val + 1, hlt'⟩ = ⟨u.val + 1, hlt⟩ :=
      Fin.ext (by simp only [finCongr_apply, Fin.val_cast])
    have hu_eq : finCongr hc.symm (finCongr hc u) = u :=
      Fin.ext (by simp only [finCongr_apply, Fin.val_cast])
    rw [hfin, hu_eq]
    exact Fin.lt_def.mpr (by
      simpa only [finCongr_apply, Fin.val_cast] using Fin.lt_def.mp hcell)

private lemma mem_descentSet_transpose_slice_congr {μ : YoungDiagram} {k : ℕ}
    (C : SubshapeChain μ k)
    (L : ∀ r : Fin (k + 1), {L : Fin (C.slice r).card ≃ ↥(C.slice r) // L.IsLinearExtension})
    {r₁ r₂ : Fin (k + 1)} (hr : r₁ = r₂) (u₁ : Fin (C.transpose.slice r₁).card)
    (u₂ : Fin (C.transpose.slice r₂).card) (hu : u₁.val = u₂.val) :
    u₁ ∈ Equiv.Perm.descentSet
        (((sliceLinearExtensionTransposeEquiv C r₁ (L r₁)).1).trans
          (cellLexLabeling (C.transpose.slice r₁))) ↔
      u₂ ∈ Equiv.Perm.descentSet
        (((sliceLinearExtensionTransposeEquiv C r₂ (L r₂)).1).trans
          (cellLexLabeling (C.transpose.slice r₂))) := by
  subst hr
  have hfin : u₁ = u₂ := Fin.ext hu
  rw [hfin]

private def tripleEquivSigma (μ : YoungDiagram) (k : ℕ) :
    SetValuedSYTTriple μ k ≃
      Σ C : SubshapeChain μ k,
        {T : StandardYoungTableau μ //
          ∀ i : Fin k, C.subshapes i = initialSubshape T (C.subshapes i).card} ×
          (∀ i : Fin k, ↥(YoungDiagram.corners (C.subshapes i))) where
  toFun Y :=
    ⟨{ subshapes := Y.subshapes, pos := Y.subshapes_pos, le := Y.subshapes_le,
       mono := Y.subshapes_mono },
     (⟨Y.base, Y.subshapes_compat⟩,
      fun i ↦ ⟨Y.corners i, YoungDiagram.mem_corners.mpr (Y.corners_isCorner i)⟩)⟩
  invFun := fun ⟨C, ⟨T, hcompat⟩, cor⟩ ↦
    { base := T
      subshapes := C.subshapes
      subshapes_pos := C.pos
      subshapes_le := C.le
      subshapes_mono := C.mono
      subshapes_compat := hcompat
      corners := fun i ↦ (cor i).1
      corners_isCorner := fun i ↦ YoungDiagram.mem_corners.mp (cor i).2 }
  left_inv _ := rfl
  right_inv := fun ⟨_, ⟨_, _⟩, _⟩ ↦ rfl

private noncomputable def transposeSetValuedSYTTripleEquiv (μ : YoungDiagram) (k : ℕ) :
    SetValuedSYTTriple μ k ≃ SetValuedSYTTriple μ.transpose k :=
  (tripleEquivSigma μ k).trans <|
    (Equiv.sigmaCongr (SubshapeChain.transposeEquiv μ k) fun C ↦
      Equiv.prodCongr
        ((C.compatibleBaseEquivSlices).trans <|
          (Equiv.piCongrRight fun r ↦ sliceLinearExtensionTransposeEquiv C r).trans
            C.transpose.compatibleBaseEquivSlices.symm)
        (Equiv.piCongrRight fun i ↦ cornerTransposeEquiv (C.subshapes i))).trans
      (tripleEquivSigma μ.transpose k).symm

/-- Global conjugation bijection `SetValuedSYT μ k ≃ SetValuedSYT μ.transpose k` preserving
the set-valued descent set. -/
noncomputable def transposeSetValuedSYTEquiv (μ : YoungDiagram) (k : ℕ) :
    SetValuedSYT μ k ≃ SetValuedSYT μ.transpose k :=
  (SetValuedSYT.tripleEquiv μ k).trans <|
    (transposeSetValuedSYTTripleEquiv μ k).trans (SetValuedSYT.tripleEquiv μ.transpose k).symm

/-- Numerical equality of entry counts between $\mu$ and $\mu'$. -/
lemma card_cells_transpose_eq (μ : YoungDiagram) (k : ℕ) :
    Fintype.card ↥μ.cells + k = Fintype.card ↥μ.transpose.cells + k := by
  rw [SetValuedSYT.card_cells_eq, SetValuedSYT.card_cells_eq, YoungDiagram.card_transpose]

private lemma mem_descentSet_of_tripleEquiv {P : Type*} [PartialOrder P] [Fintype P]
    {n k : ℕ} (hcard : Fintype.card P = n) (ω : P ≃ Fin n) (X : SetValuedLinTriple P n k)
    (j : Fin (Fintype.card P + k)) :
    j ∈ ((SetValuedLinearExtension.tripleEquiv hcard k).symm X).descentSet
        (ω.trans (finCongr hcard.symm)) ↔
      (∃ i : Fin k, j.val = X.thresholds i + i.val) ∨
        ∃ v : Fin n,
          v ∈ Equiv.Perm.descentSet (X.linExt.trans ω) ∧
          (∀ i : Fin k, X.thresholds i ≠ v.val + 1) ∧
          j.val = v.val + (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ v.val).card := by
  let S := (SetValuedLinearExtension.tripleEquiv hcard k).symm X
  let ω' := ω.trans (finCongr hcard.symm)
  have hE : j ∈ S.extraEntries ↔ ∃ i : Fin k, j.val = X.thresholds i + i.val := by
    rw [SetValuedLinearExtension.extraEntries_tripleEquiv_symm hcard X, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Fin.ext_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  by_cases hjE : j ∈ S.extraEntries
  · exact ⟨fun _ ↦ Or.inl (hE.mp hjE), fun _ ↦ S.extraEntries_subset_descentSet ω' hjE⟩
  · refine ⟨fun hjD ↦ Or.inr ?_, fun h ↦ ?_⟩
    · rcases SetValuedLinearExtension.mem_descentSet_iff.mp hjD with hjE' | ⟨hj_lt, -, hj1NotE, hω⟩
      · exact False.elim (hjE hjE')
      · have hj_min : j = S.minEntry (S.cellOf j) :=
          not_ne_iff.mp (SetValuedLinearExtension.mem_extraEntries_iff.not.mp hjE)
        have hj1_min : (⟨j.val + 1, hj_lt⟩ : Fin (Fintype.card P + k)) =
            S.minEntry (S.cellOf ⟨j.val + 1, hj_lt⟩) :=
          not_ne_iff.mp (SetValuedLinearExtension.mem_extraEntries_iff.not.mp hj1NotE)
        let v : Fin n := X.linExt.symm (S.cellOf j)
        let w : Fin n := X.linExt.symm (S.cellOf ⟨j.val + 1, hj_lt⟩)
        have hv_val : j.val =
            v.val + (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ v.val).card := by
          have hm := SetValuedLinearExtension.minEntry_tripleEquiv_symm hcard X (X.linExt v)
          simp only [v, Equiv.apply_symm_apply] at hm
          exact (congrArg Fin.val hj_min).trans hm
        have hw_val : j.val + 1 =
            w.val + (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ w.val).card := by
          have hm := SetValuedLinearExtension.minEntry_tripleEquiv_symm hcard X (X.linExt w)
          simp only [w, Equiv.apply_symm_apply] at hm
          exact (congrArg Fin.val hj1_min).trans hm
        have hvw : v.val < w.val := by
          by_contra hge
          have hle := Finset.card_le_card (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            (Finset.mem_filter.mp hi).2.trans (le_of_not_gt hge)⟩ :
            (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ w.val) ⊆
              Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ v.val)
          omega
        have hsub_vw : (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ v.val) ⊆
            Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ w.val :=
          fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            (Finset.mem_filter.mp hi).2.trans hvw.le⟩
        have hcard_vw := Finset.card_le_card hsub_vw
        have hw_eq : w.val = v.val + 1 := by omega
        have hfilt_eq := Finset.eq_of_subset_of_card_le hsub_vw (by omega)
        have hv_thr : ∀ i : Fin k, X.thresholds i ≠ v.val + 1 := fun i hi_eq ↦ by
          have hi_w : i ∈ Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ w.val :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
          rw [← hfilt_eq] at hi_w
          have := (Finset.mem_filter.mp hi_w).2; omega
        have hv_lt : v.val + 1 < n := hw_eq ▸ w.isLt
        have hw_fin : (⟨v.val + 1, hv_lt⟩ : Fin n) = w := Fin.ext hw_eq.symm
        refine ⟨v, ?_, hv_thr, hv_val⟩
        rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
        refine ⟨hv_lt, ?_⟩
        rw [hw_fin]; change ω (X.linExt w) < ω (X.linExt v)
        simp only [v, w, Equiv.apply_symm_apply]
        exact Fin.lt_def.mpr (Fin.lt_def.mp hω)
    · rcases h with hex | ⟨v, hvD, hvThr, hj_val⟩
      · exact False.elim (hjE (hE.mpr hex))
      · rcases (Equiv.Perm.isDescentAt_iff _ v).mp ((Equiv.Perm.mem_descentSet_iff _ v).mp hvD)
          with ⟨hv_lt, hω_lt⟩
        let v1 : Fin n := ⟨v.val + 1, hv_lt⟩
        have hfilt_eq : (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ v1.val) =
            Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ v.val := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, v1]
          exact ⟨fun hle ↦ Nat.le_of_lt_succ (lt_of_le_of_ne hle (hvThr i)),
            fun hle ↦ hle.trans (Nat.le_succ v.val)⟩
        have hm0 := SetValuedLinearExtension.minEntry_tripleEquiv_symm hcard X (X.linExt v)
        have hm1 := SetValuedLinearExtension.minEntry_tripleEquiv_symm hcard X (X.linExt v1)
        simp only [Equiv.symm_apply_apply] at hm0 hm1
        have hj_eq : j = S.minEntry (X.linExt v) := Fin.ext (hj_val.trans hm0.symm)
        have hj1_val : (S.minEntry (X.linExt v1)).val = j.val + 1 := by
          rw [hm1, hfilt_eq, hj_val]; change v.val + 1 + _ = v.val + _ + 1; omega
        have hj_lt : j.val + 1 < Fintype.card P + k := hj1_val ▸ (S.minEntry (X.linExt v1)).isLt
        have hj1_eq : (⟨j.val + 1, hj_lt⟩ : Fin (Fintype.card P + k)) = S.minEntry (X.linExt v1) :=
          Fin.ext hj1_val.symm
        refine SetValuedLinearExtension.mem_descentSet_iff.mpr (Or.inr ⟨hj_lt, hjE, ?_, ?_⟩)
        · rw [hj1_eq, SetValuedLinearExtension.mem_extraEntries_iff,
            SetValuedLinearExtension.cellOf_minEntry]
          exact not_not.mpr rfl
        · rw [hj1_eq, hj_eq]
          change ω' (S.cellOf (S.minEntry (X.linExt v1))) < ω' (S.cellOf (S.minEntry (X.linExt v)))
          rw [SetValuedLinearExtension.cellOf_minEntry, SetValuedLinearExtension.cellOf_minEntry]
          exact Fin.lt_def.mpr (Fin.lt_def.mp hω_lt)

/-- `transposeSetValuedSYTEquiv` preserves the set-valued descent set entrywise. -/
theorem descentSet_transposeSetValuedSYTEquiv (μ : YoungDiagram) (k : ℕ)
    (S : SetValuedSYT μ k) :
    SetValuedSYT.descentSet (transposeSetValuedSYTEquiv μ k S) =
      (SetValuedSYT.descentSet S).map (finCongr (card_cells_transpose_eq μ k)).toEmbedding := by
  let Y := SetValuedSYT.tripleEquiv μ k S
  let Y' := transposeSetValuedSYTTripleEquiv μ k Y
  let X := SetValuedLinearExtension.tripleEquiv (SetValuedSYT.card_cells_eq μ) k S
  let X' := SetValuedLinearExtension.tripleEquiv (SetValuedSYT.card_cells_eq μ.transpose) k
    (transposeSetValuedSYTEquiv μ k S)
  have hX_symm : (SetValuedLinearExtension.tripleEquiv (SetValuedSYT.card_cells_eq μ) k).symm X =
      S := Equiv.symm_apply_apply _ S
  have hX'_symm :
      (SetValuedLinearExtension.tripleEquiv (SetValuedSYT.card_cells_eq μ.transpose) k).symm X' =
        transposeSetValuedSYTEquiv μ k S := Equiv.symm_apply_apply _ _
  have hY_eq : SetValuedSYT.tripleEquiv μ.transpose k (transposeSetValuedSYTEquiv μ k S) = Y' :=
    Equiv.apply_symm_apply _ Y'
  have hthr_X : ∀ i : Fin k, X.thresholds i = (Y.subshapes i).card := fun i ↦
    (SetValuedSYT.card_subshapes_tripleEquiv S i).symm
  have hthr_X' : ∀ i : Fin k, X'.thresholds i = (Y'.subshapes i).card := fun i ↦ by
    have hc := SetValuedSYT.card_subshapes_tripleEquiv (transposeSetValuedSYTEquiv μ k S) i
    rw [hY_eq] at hc; exact hc.symm
  have hthr_eq : ∀ i : Fin k, X'.thresholds i = X.thresholds i := fun i ↦ by
    rw [hthr_X', hthr_X]
    change ((Y.subshapes i).transpose).card = (Y.subshapes i).card
    exact YoungDiagram.card_transpose _
  have hlin_X : X.linExt = Y.base.toTableau.symm := by
    ext r : 1
    have hb : Y.base (X.linExt r) = X.linExt.symm (X.linExt r) :=
      SetValuedSYT.base_tripleEquiv_apply S (X.linExt r)
    rw [Equiv.symm_apply_apply] at hb
    exact (Y.base.toTableau.symm_apply_apply (X.linExt r)).symm.trans
      (congrArg Y.base.toTableau.symm hb)
  have hlin_X' : X'.linExt = Y'.base.toTableau.symm := by
    ext r : 1
    have hb : (SetValuedSYT.tripleEquiv μ.transpose k (transposeSetValuedSYTEquiv μ k S)).base
        (X'.linExt r) = X'.linExt.symm (X'.linExt r) :=
      SetValuedSYT.base_tripleEquiv_apply (transposeSetValuedSYTEquiv μ k S) (X'.linExt r)
    rw [hY_eq, Equiv.symm_apply_apply] at hb
    exact (Y'.base.toTableau.symm_apply_apply (X'.linExt r)).symm.trans
      (congrArg Y'.base.toTableau.symm hb)
  let C : SubshapeChain μ k :=
    { subshapes := Y.subshapes, pos := Y.subshapes_pos, le := Y.subshapes_le,
      mono := Y.subshapes_mono }
  have hnonthr_des : ∀ v : Fin μ.card, (∀ i : Fin k, (C.subshapes i).card ≠ v.val + 1) →
      (finCongr (YoungDiagram.card_transpose μ).symm v ∈
          Equiv.Perm.descentSet (Y'.base.toTableau.symm.trans (rowMajorLabeling μ.transpose)) ↔
        v ∈ Equiv.Perm.descentSet (Y.base.toTableau.symm.trans (rowMajorLabeling μ))) := by
    intro v hv_thr
    let T_compat : {T : StandardYoungTableau μ //
        ∀ i : Fin k, C.subshapes i = initialSubshape T (C.subshapes i).card} :=
      ⟨Y.base, Y.subshapes_compat⟩
    let L := C.compatibleBaseEquivSlices T_compat
    let L' := fun r ↦ sliceLinearExtensionTransposeEquiv C r (L r)
    let T'_compat := C.transpose.compatibleBaseEquivSlices.symm L'
    have hY'_base : Y'.base = T'_compat.1 := rfl
    let v' : Fin μ.transpose.card := finCongr (YoungDiagram.card_transpose μ).symm v
    have hv_thr' : ∀ i : Fin k, (C.transpose.subshapes i).card ≠ v'.val + 1 := fun i ↦ by
      change ((C.subshapes i).transpose).card ≠ v.val + 1
      rw [YoungDiagram.card_transpose]; exact hv_thr i
    rw [show Y'.base = T'_compat.1 from hY'_base,
      C.transpose.mem_descentSet_compatibleBase_iff T'_compat hv_thr',
      C.mem_descentSet_compatibleBase_iff T_compat hv_thr]
    have hL'_eq : C.transpose.compatibleBaseEquivSlices T'_compat = L' :=
      Equiv.apply_symm_apply _ L'
    have hvb_eq : C.transpose.valBlock v'.val = C.valBlock v.val := by
      ext; dsimp only [SubshapeChain.valBlock, SubshapeChain.transpose, v']
      congr 1; ext i; simp [YoungDiagram.card_transpose]
    rw [hL'_eq]
    have hb := C.val_mem_block_valBlock v
    let u : Fin (C.slice (C.valBlock v.val)).card := ⟨v.val - (C.lower (C.valBlock v.val)).card, by
      rw [C.card_slice]; omega⟩
    let u_tr : Fin (C.transpose.slice (C.valBlock v.val)).card :=
      finCongr (C.card_transpose_slice (C.valBlock v.val)).symm u
    refine ⟨fun ⟨hup', hu'⟩ ↦ ?_, fun ⟨hup, hu⟩ ↦ ?_⟩
    · have hup : v.val + 1 < (C.upper (C.valBlock v.val)).card := by
        rw [hvb_eq, C.card_transpose_upper] at hup'; exact hup'
      refine ⟨hup, (mem_descentSet_sliceLinearExtensionTransposeEquiv C (C.valBlock v.val)
        (L (C.valBlock v.val)) u).mp ?_⟩
      exact (mem_descentSet_transpose_slice_congr C L hvb_eq _ u_tr
        (by dsimp only [u_tr, u]; rw [hvb_eq, C.card_transpose_lower]; simp [v'])).mp hu'
    · have hup' : v'.val + 1 < (C.transpose.upper (C.transpose.valBlock v'.val)).card := by
        rw [hvb_eq, C.card_transpose_upper]; exact hup
      refine ⟨hup', (mem_descentSet_transpose_slice_congr C L hvb_eq _ u_tr
        (by dsimp only [u_tr, u]; rw [hvb_eq, C.card_transpose_lower]; simp [v'])).mpr ?_⟩
      exact (mem_descentSet_sliceLinearExtensionTransposeEquiv C (C.valBlock v.val)
        (L (C.valBlock v.val)) u).mpr hu
  ext j'
  rw [Finset.mem_map_equiv]
  let j : Fin (Fintype.card ↥μ.cells + k) := (finCongr (card_cells_transpose_eq μ k)).symm j'
  change j' ∈ SetValuedSYT.descentSet (transposeSetValuedSYTEquiv μ k S) ↔
    j ∈ SetValuedSYT.descentSet S
  rw [SetValuedSYT.descentSet_def, SetValuedSYT.descentSet_def]
  conv_lhs => rw [← hX'_symm]
  conv_rhs => rw [← hX_symm]
  rw [mem_descentSet_of_tripleEquiv (SetValuedSYT.card_cells_eq μ.transpose)
      (rowMajorLabeling μ.transpose) X' j',
    mem_descentSet_of_tripleEquiv (SetValuedSYT.card_cells_eq μ) (rowMajorLabeling μ) X j]
  have hj_val : j'.val = j.val := by simp [j]
  simp only [hj_val, hthr_eq]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨v', hv'D, hv'Thr, hjv'⟩
    let v : Fin μ.card := finCongr (YoungDiagram.card_transpose μ) v'
    have hv_thr_C : ∀ i : Fin k, (C.subshapes i).card ≠ v.val + 1 := fun i ↦ by
      rw [show (C.subshapes i).card = X.thresholds i from (hthr_X i).symm]; exact hv'Thr i
    rw [hlin_X'] at hv'D
    have hv'_eq : finCongr (YoungDiagram.card_transpose μ).symm v = v' :=
      Fin.ext (by simp only [v, finCongr_apply, Fin.val_cast])
    rw [← hv'_eq] at hv'D
    have hvD := (hnonthr_des v hv_thr_C).mp hv'D
    rw [← hlin_X] at hvD
    exact ⟨v, hvD, hv'Thr, hjv'⟩
  · rintro ⟨v, hvD, hvThr, hjv⟩
    let v' : Fin μ.transpose.card := finCongr (YoungDiagram.card_transpose μ).symm v
    have hv_thr_C : ∀ i : Fin k, (C.subshapes i).card ≠ v.val + 1 := fun i ↦ by
      rw [show (C.subshapes i).card = X.thresholds i from (hthr_X i).symm]; exact hvThr i
    rw [hlin_X] at hvD
    have hv'D := (hnonthr_des v hv_thr_C).mpr hvD
    rw [← hlin_X'] at hv'D
    exact ⟨v', hv'D, hvThr, hjv⟩

/-- Theorem 22 (`\label{thm:Equidistribution}`, Section 7, lines 908–914): for any partition $\mu$,
any $k \ge 0$, and any subset $D \subseteq \mathrm{Fin}(|\mu| + k)$, set-valued standard Young
tableaux of shape $\mu$ with descent set $D$ are in bijection with those of conjugate shape $\mu'$
with descent set $D$. -/
noncomputable def equivSetValuedSYTTransposeDescentSet (μ : YoungDiagram) (k : ℕ)
    (D : Finset (Fin (Fintype.card ↥μ.cells + k))) :
    {S : SetValuedSYT μ k // SetValuedSYT.descentSet S = D} ≃
      {S' : SetValuedSYT μ.transpose k //
        SetValuedSYT.descentSet S' =
          D.map (finCongr (card_cells_transpose_eq μ k)).toEmbedding} where
  toFun := fun ⟨S, hD⟩ ↦
    ⟨transposeSetValuedSYTEquiv μ k S, by rw [descentSet_transposeSetValuedSYTEquiv, hD]⟩
  invFun := fun ⟨S', hD'⟩ ↦
    ⟨(transposeSetValuedSYTEquiv μ k).symm S', by
      have h := descentSet_transposeSetValuedSYTEquiv μ k ((transposeSetValuedSYTEquiv μ k).symm S')
      rw [Equiv.apply_symm_apply, hD'] at h
      exact Finset.map_injective (finCongr (card_cells_transpose_eq μ k)).toEmbedding h.symm⟩
  left_inv := fun ⟨S, _⟩ ↦ Subtype.ext ((transposeSetValuedSYTEquiv μ k).left_inv S)
  right_inv := fun ⟨S', _⟩ ↦ Subtype.ext ((transposeSetValuedSYTEquiv μ k).right_inv S')

/-- Conjugation via `transposeSetValuedSYTEquiv` preserves the set-valued comajor index
$\mathrm{comaj}^{+k}$. -/
@[simp]
theorem comaj_transposeSetValuedSYTEquiv (μ : YoungDiagram) (k : ℕ) (S : SetValuedSYT μ k) :
    SetValuedSYT.comaj (transposeSetValuedSYTEquiv μ k S) = SetValuedSYT.comaj S := by
  rw [SetValuedSYT.comaj_def, SetValuedSYT.comaj_def, SetValuedLinearExtension.comaj_def,
    SetValuedLinearExtension.comaj_def, ← SetValuedSYT.descentSet_def,
    ← SetValuedSYT.descentSet_def, descentSet_transposeSetValuedSYTEquiv, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Equiv.coe_toEmbedding, finCongr_apply, Fin.val_cast]
  have hcard_eq := card_cells_transpose_eq μ k
  omega

/-- Immediate $q$-comajor corollary of Theorem 22: $\sum_{S \in \mathrm{SYT}^{+k}(\mu)}
q^{\mathrm{comaj}^{+k}(S)} = \sum_{S' \in \mathrm{SYT}^{+k}(\mu')} q^{\mathrm{comaj}^{+k}(S')}$. -/
theorem sum_comaj_pow_setValuedSYT_transpose {R : Type*} [CommSemiring R] (μ : YoungDiagram)
    (k : ℕ) (q : R) :
    (∑ S : SetValuedSYT μ k, q ^ SetValuedSYT.comaj S) =
      ∑ S' : SetValuedSYT μ.transpose k, q ^ SetValuedSYT.comaj S' := by
  rw [← Equiv.sum_comp (transposeSetValuedSYTEquiv μ k)]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [comaj_transposeSetValuedSYTEquiv]


end Papers.arxiv_2410_04860
