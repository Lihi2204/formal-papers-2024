module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schreier-Aigner, "Growth diagram
   proofs for the Littlewood identities", arXiv:2404.04014, https://arxiv.org/abs/2404.04014,
   DOI: https://doi.org/10.5070/c66165695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04014.RibbonPredicates

/-!
# Primal Compatibility, Multiset Encodings, and Row Insertion `F^row`

Primal interlacing compatibility, active removable rows, multiset encodings `remMultiset` and
`addMultiset`, cardinality bijections on `downSet`/`downSetUpTo`/`upSet`, and the symmetric row
insertion local growth rules `rowGrowthRules` (`F^row`) for Florian Schreier-Aigner, *Growth
diagram proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Section 2.2 and Remark 2.9). All
declarations in this module rely only on standard Lean axioms.

## Main declarations

- Compatibility & active rows: `PrimalCompatible`, `both_interlacedBy_iff`,
  `interlacedBy_both_iff`, `downSetUpTo_nonempty_iff`, `removableRows`, `remRowAt`,
  `remRowAt_comm`, `remRowCap`.
- Multiset encodings & `F^row`: `remMultiset`, `addMultiset`, `rowPosDelta`, `remMultisetEquiv`,
  `addMultisetEquiv`, `remMultisetUpToEquiv`, `card_downSet_one`, `card_upSet_one`,
  `rowInsertBij`, `rowGrowthRules`, `rowGrowthRules_isSymmetric`.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### Primal Compatibility, Positions, and Multiset Encodings -/

/-- Row-interlacing compatibility condition for primal commutation sets `(lam, rho)`. -/
def PrimalCompatible (lam rho : YoungDiagram) : Prop :=
  ∀ i : ℕ, max (lam.rowLen (i + 1)) (rho.rowLen (i + 1)) ≤ min (lam.rowLen i) (rho.rowLen i)
theorem primalCompatible_def (lam rho : YoungDiagram) : PrimalCompatible lam rho =
    ∀ i : ℕ, max (lam.rowLen (i + 1)) (rho.rowLen (i + 1)) ≤
      min (lam.rowLen i) (rho.rowLen i) := by rfl
@[simp, grind =] theorem primalCompatible_iff {lam rho : YoungDiagram} : PrimalCompatible lam rho ↔
    ∀ i : ℕ, max (lam.rowLen (i + 1)) (rho.rowLen (i + 1)) ≤
      min (lam.rowLen i) (rho.rowLen i) := Iff.rfl
theorem primalCompatible_comm {lam rho : YoungDiagram} :
    PrimalCompatible lam rho ↔ PrimalCompatible rho lam := by
  simp only [primalCompatible_iff, max_comm, min_comm]

private theorem primalCompatible_iff_lt {lam rho : YoungDiagram} :
    PrimalCompatible lam rho ↔ ∀ i < max (lam.colLen 0) (rho.colLen 0),
      max (lam.rowLen (i + 1)) (rho.rowLen (i + 1)) ≤ min (lam.rowLen i) (rho.rowLen i) := by
  rw [primalCompatible_iff]; refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : i < max (lam.colLen 0) (rho.colLen 0); · exact h i hi
  rw [not_lt, max_le_iff] at hi
  simp [YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega : lam.colLen 0 ≤ i + 1),
    YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega : rho.colLen 0 ≤ i + 1),
    YoungDiagram.rowLen_eq_zero_of_colLen_le hi.1, YoungDiagram.rowLen_eq_zero_of_colLen_le hi.2]

/-- Scoped decidable instance for `PrimalCompatible`. -/
scoped instance instDecidablePrimalCompatible (lam rho : YoungDiagram) :
    Decidable (PrimalCompatible lam rho) :=
  decidable_of_iff (∀ i ∈ Finset.range (max (lam.colLen 0) (rho.colLen 0)),
    max (lam.rowLen (i + 1)) (rho.rowLen (i + 1)) ≤ min (lam.rowLen i) (rho.rowLen i))
    (by simp only [Finset.mem_range, ← primalCompatible_iff_lt])

/-- Row-length characterization of `lam.InterlacedBy μ ∧ rho.InterlacedBy μ`. -/
theorem both_interlacedBy_iff {lam rho μ : YoungDiagram} :
    lam.InterlacedBy μ ∧ rho.InterlacedBy μ ↔
      ∀ i, (lam ⊔ rho).rowLen (i + 1) ≤ μ.rowLen i ∧ μ.rowLen i ≤ (lam ⊓ rho).rowLen i := by
  simp only [YoungDiagram.interlacedBy_iff, rowLen_sup, rowLen_inf, max_le_iff, le_min_iff]
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨⟨(h1 i).1, (h2 i).1⟩, ⟨(h1 i).2, (h2 i).2⟩⟩,
    fun h ↦ ⟨fun i ↦ ⟨(h i).1.1, (h i).2.1⟩, fun i ↦ ⟨(h i).1.2, (h i).2.2⟩⟩⟩

/-- Row-length characterization of `ν.InterlacedBy lam ∧ ν.InterlacedBy rho`. -/
theorem interlacedBy_both_iff {lam rho ν : YoungDiagram} :
    ν.InterlacedBy lam ∧ ν.InterlacedBy rho ↔
      ∀ i, ν.rowLen (i + 1) ≤ (lam ⊓ rho).rowLen i ∧ (lam ⊔ rho).rowLen i ≤ ν.rowLen i := by
  simp only [YoungDiagram.interlacedBy_iff, rowLen_sup, rowLen_inf, max_le_iff, le_min_iff]
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨⟨(h1 i).1, (h2 i).1⟩, ⟨(h1 i).2, (h2 i).2⟩⟩,
    fun h ↦ ⟨fun i ↦ ⟨(h i).1.1, (h i).2.1⟩, fun i ↦ ⟨(h i).1.2, (h i).2.2⟩⟩⟩

theorem downSet_eq_of_inf_sup_eq {lam₁ rho₁ lam₂ rho₂ : YoungDiagram}
    (hinf : lam₁ ⊓ rho₁ = lam₂ ⊓ rho₂) (hsup : lam₁ ⊔ rho₁ = lam₂ ⊔ rho₂) (k : ℕ) :
    downSet lam₁ rho₁ k = downSet lam₂ rho₂ k := by
  ext μ; simp only [mem_downSet, ← and_assoc, both_interlacedBy_iff, hinf, hsup]

theorem upSet_eq_of_inf_sup_eq {lam₁ rho₁ lam₂ rho₂ : YoungDiagram}
    (hinf : lam₁ ⊓ rho₁ = lam₂ ⊓ rho₂) (hsup : lam₁ ⊔ rho₁ = lam₂ ⊔ rho₂) (k : ℕ) :
    upSet lam₁ rho₁ k = upSet lam₂ rho₂ k := by
  ext ν; simp only [mem_upSet, ← and_assoc, interlacedBy_both_iff, hinf, hsup]

theorem downSet_eq_empty_of_not_primalCompatible {lam rho : YoungDiagram}
    (h : ¬ PrimalCompatible lam rho) (k : ℕ) : downSet lam rho k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro μ hμ
  rw [mem_downSet, ← and_assoc, both_interlacedBy_iff] at hμ
  exact h (primalCompatible_iff.mpr fun i ↦ by
    have := hμ.1 i; rw [rowLen_sup, rowLen_inf] at this; exact le_trans this.1 this.2)

theorem downSetUpTo_eq_empty_of_not_primalCompatible {lam rho : YoungDiagram}
    (h : ¬ PrimalCompatible lam rho) (k : ℕ) : downSetUpTo lam rho k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro μ hμ; rw [mem_downSetUpTo] at hμ
  rcases hμ with ⟨i, _, hi⟩; simp [downSet_eq_empty_of_not_primalCompatible h i] at hi

theorem upSet_eq_empty_of_not_primalCompatible {lam rho : YoungDiagram}
    (h : ¬ PrimalCompatible lam rho) (k : ℕ) : upSet lam rho k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro ν hν
  rw [mem_upSet, ← and_assoc, interlacedBy_both_iff] at hν
  exact h (primalCompatible_iff.mpr fun i ↦ by
    have h0 := (hν.1 i).1; have h1 := (hν.1 (i + 1)).2
    rw [rowLen_inf] at h0; rw [rowLen_sup] at h1; exact le_trans h1 h0)

theorem inf_mem_downSet_zero {lam rho : YoungDiagram} (h : PrimalCompatible lam rho) :
    lam ⊓ rho ∈ downSet lam rho 0 := by
  rw [mem_downSet, ← and_assoc, both_interlacedBy_iff]
  exact ⟨fun i ↦ by simpa [rowLen_sup, rowLen_inf] using h i, by omega⟩

theorem sup_mem_upSet_zero {lam rho : YoungDiagram} (h : PrimalCompatible lam rho) :
    lam ⊔ rho ∈ upSet lam rho 0 := by
  rw [mem_upSet, ← and_assoc, interlacedBy_both_iff]
  exact ⟨fun i ↦ by simpa [rowLen_sup, rowLen_inf] using h i, by omega⟩

@[simp, grind =] theorem downSetUpTo_nonempty_iff {lam rho : YoungDiagram} {k : ℕ} :
    (downSetUpTo lam rho k).Nonempty ↔ PrimalCompatible lam rho := by
  refine ⟨fun ⟨μ, hμ⟩ ↦ ?_, fun h ↦ ⟨lam ⊓ rho, mem_downSetUpTo.mpr ⟨0, Nat.zero_le _,
    inf_mem_downSet_zero h⟩⟩⟩
  by_contra hnc; simp [downSetUpTo_eq_empty_of_not_primalCompatible hnc k] at hμ

theorem exists_mem_downSetUpTo_iff {lam rho : YoungDiagram} {k : ℕ} :
    (∃ μ, μ ∈ downSetUpTo lam rho k) ↔ PrimalCompatible lam rho := downSetUpTo_nonempty_iff

private def remRowsAux (inf sup : YoungDiagram) : Finset ℕ :=
  (Finset.range (inf.colLen 0)).filter fun r ↦ sup.rowLen (r + 1) < inf.rowLen r

/-- Active row indices where `(lam, rho)` admits a nonempty removable ribbon. -/
def removableRows (lam rho : YoungDiagram) : Finset ℕ := remRowsAux (lam ⊓ rho) (lam ⊔ rho)
theorem removableRows_def (lam rho : YoungDiagram) : removableRows lam rho =
    (Finset.range ((lam ⊓ rho).colLen 0)).filter fun r ↦
      (lam ⊔ rho).rowLen (r + 1) < (lam ⊓ rho).rowLen r := by rfl

@[simp, grind =] theorem mem_removableRows {lam rho : YoungDiagram} {r : ℕ} :
    r ∈ removableRows lam rho ↔
      max (lam.rowLen (r + 1)) (rho.rowLen (r + 1)) < min (lam.rowLen r) (rho.rowLen r) := by
  rw [removableRows_def, Finset.mem_filter, Finset.mem_range, rowLen_sup, rowLen_inf]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_contra hge; have := YoungDiagram.rowLen_eq_zero_of_colLen_le (not_lt.mp hge)
  rw [rowLen_inf] at this; omega

theorem removableRows_comm (lam rho : YoungDiagram) :
    removableRows lam rho = removableRows rho lam := by
  simp only [removableRows, remRowsAux, inf_comm, sup_comm]

/-- Order-preserving row index of the `t`-th removable ribbon position from the bottom. -/
def remRowAt (lam rho : YoungDiagram) : Fin (removableRows lam rho).card ↪o ℕ :=
  (removableRows lam rho).orderEmbOfFin rfl
theorem remRowAt_def (lam rho : YoungDiagram) :
    remRowAt lam rho = (removableRows lam rho).orderEmbOfFin rfl := by rfl

/-- Every active removable row `r ∈ removableRows lam rho` is `remRowAt lam rho t` for some `t`. -/
theorem exists_remRowAt_of_mem {lam rho : YoungDiagram} {r : ℕ}
    (hr : r ∈ removableRows lam rho) : ∃ t, remRowAt lam rho t = r := by
  obtain ⟨t, ht⟩ := ((removableRows lam rho).orderIsoOfFin rfl).surjective ⟨r, hr⟩
  exact ⟨t, congrArg Subtype.val ht⟩

private theorem orderEmbOfFin_congr {S₁ S₂ : Finset ℕ} (hS : S₁ = S₂) (t : Fin S₁.card) :
    S₁.orderEmbOfFin rfl t = S₂.orderEmbOfFin rfl (t.cast (congrArg Finset.card hS)) := by
  subst hS; rfl

/-- Swapping `lam` and `rho` agrees on `remRowAt` up to `Fin.cast`. -/
theorem remRowAt_comm (lam rho : YoungDiagram) (t : Fin (removableRows lam rho).card) :
    remRowAt lam rho t =
      remRowAt rho lam (t.cast (congrArg Finset.card (removableRows_comm lam rho))) := by
  rw [remRowAt_def, remRowAt_def]; exact orderEmbOfFin_congr (removableRows_comm lam rho) t

/-- Maximum ribbon length at position `t` for `(lam, rho)`. -/
def remRowCap (lam rho : YoungDiagram) (t : Fin (removableRows lam rho).card) : ℕ :=
  (lam ⊓ rho).rowLen (remRowAt lam rho t) - (lam ⊔ rho).rowLen (remRowAt lam rho t + 1)
theorem remRowCap_def (lam rho : YoungDiagram) (t : Fin (removableRows lam rho).card) :
    remRowCap lam rho t = (lam ⊓ rho).rowLen (remRowAt lam rho t) -
      (lam ⊔ rho).rowLen (remRowAt lam rho t + 1) := by rfl
@[simp, grind =] theorem remRowCap_apply (lam rho : YoungDiagram)
    (t : Fin (removableRows lam rho).card) : remRowCap lam rho t =
      min (lam.rowLen (remRowAt lam rho t)) (rho.rowLen (remRowAt lam rho t)) -
        max (lam.rowLen (remRowAt lam rho t + 1)) (rho.rowLen (remRowAt lam rho t + 1)) := by
  rw [remRowCap_def, rowLen_inf, rowLen_sup]

theorem remRowCap_pos (lam rho : YoungDiagram) (t : Fin (removableRows lam rho).card) :
    0 < remRowCap lam rho t := by
  have ht := Finset.orderEmbOfFin_mem (removableRows lam rho) rfl t
  rw [← remRowAt_def, mem_removableRows] at ht; rw [remRowCap_apply]; omega

private def succMultiset {d : ℕ} (g : Fin d → ℕ) : Multiset (Fin (d + 1)) :=
  ∑ t : Fin d, Multiset.replicate (g t) t.succ
@[simp] private theorem count_succMultiset_zero {d : ℕ} (g : Fin d → ℕ) :
    (succMultiset g).count 0 = 0 := by
  rw [succMultiset, Multiset.count_sum']; simp [Multiset.count_replicate, Fin.succ_ne_zero]
@[simp] private theorem count_succMultiset_succ {d : ℕ} (g : Fin d → ℕ) (t : Fin d) :
    (succMultiset g).count t.succ = g t := by
  rw [succMultiset, Multiset.count_sum']; simp [Multiset.count_replicate, Fin.succ_inj]
private theorem eq_succMultiset_of_notMem_zero {d : ℕ} {R : Multiset (Fin (d + 1))}
    (h0 : (0 : Fin (d + 1)) ∉ R) : R = succMultiset (fun t ↦ R.count t.succ) := by
  ext x; refine Fin.cases (by rw [Multiset.count_eq_zero.mpr h0, count_succMultiset_zero])
    (fun t ↦ by rw [count_succMultiset_succ]) x
private theorem eq_replicate_zero_add_succMultiset {d : ℕ} (S : Multiset (Fin (d + 1))) :
    S = Multiset.replicate (S.count 0) 0 + succMultiset (fun t ↦ S.count t.succ) := by
  ext x; refine Fin.cases (by simp)
    (fun t ↦ by simp [Multiset.count_replicate, Ne.symm (Fin.succ_ne_zero t)]) x

/-- Multiset encoding `R(μ)` of `μ ∈ downSet lam rho j` in `Fin (d + 1)` omitting `0`. -/
def remMultiset (lam rho μ : YoungDiagram) : Multiset (Fin ((removableRows lam rho).card + 1)) :=
  ∑ t : Fin (removableRows lam rho).card,
    Multiset.replicate ((lam ⊓ rho).rowLen (remRowAt lam rho t) - μ.rowLen (remRowAt lam rho t))
      t.succ
theorem remMultiset_def (lam rho μ : YoungDiagram) : remMultiset lam rho μ =
    ∑ t : Fin (removableRows lam rho).card, Multiset.replicate
      ((lam ⊓ rho).rowLen (remRowAt lam rho t) - μ.rowLen (remRowAt lam rho t)) t.succ := by rfl

theorem count_remMultiset_zero (lam rho μ : YoungDiagram) :
    (remMultiset lam rho μ).count 0 = 0 := count_succMultiset_zero _
@[simp] theorem zero_notMem_remMultiset (lam rho μ : YoungDiagram) :
    (0 : Fin ((removableRows lam rho).card + 1)) ∉ remMultiset lam rho μ :=
  Multiset.count_eq_zero.mp (count_remMultiset_zero lam rho μ)
@[simp, grind =] theorem count_remMultiset_succ (lam rho μ : YoungDiagram)
    (t : Fin (removableRows lam rho).card) : (remMultiset lam rho μ).count t.succ =
      min (lam.rowLen (remRowAt lam rho t)) (rho.rowLen (remRowAt lam rho t)) -
        μ.rowLen (remRowAt lam rho t) := by
  rw [remMultiset_def, ← rowLen_inf]; exact count_succMultiset_succ _ t

/-- Multiset encoding `S(ν)` of `ν ∈ upSet lam rho k` in `Fin (d + 1)`. -/
def addMultiset (lam rho ν : YoungDiagram) : Multiset (Fin ((removableRows lam rho).card + 1)) :=
  Multiset.replicate (ν.rowLen 0 - (lam ⊔ rho).rowLen 0) 0 +
    ∑ t : Fin (removableRows lam rho).card, Multiset.replicate
      (ν.rowLen (remRowAt lam rho t + 1) - (lam ⊔ rho).rowLen (remRowAt lam rho t + 1)) t.succ
theorem addMultiset_def (lam rho ν : YoungDiagram) : addMultiset lam rho ν =
    Multiset.replicate (ν.rowLen 0 - (lam ⊔ rho).rowLen 0) 0 +
      ∑ t : Fin (removableRows lam rho).card, Multiset.replicate
        (ν.rowLen (remRowAt lam rho t + 1) - (lam ⊔ rho).rowLen (remRowAt lam rho t + 1))
        t.succ := by rfl

@[simp, grind =] theorem count_addMultiset_zero (lam rho ν : YoungDiagram) :
    (addMultiset lam rho ν).count 0 = ν.rowLen 0 - max (lam.rowLen 0) (rho.rowLen 0) := by
  rw [addMultiset_def, ← rowLen_sup, Multiset.count_add, Multiset.count_sum']
  simp [Multiset.count_replicate, Fin.succ_ne_zero]
@[simp, grind =] theorem count_addMultiset_succ (lam rho ν : YoungDiagram)
    (t : Fin (removableRows lam rho).card) : (addMultiset lam rho ν).count t.succ =
      ν.rowLen (remRowAt lam rho t + 1) -
        max (lam.rowLen (remRowAt lam rho t + 1)) (rho.rowLen (remRowAt lam rho t + 1)) := by
  rw [addMultiset_def, ← rowLen_sup, Multiset.count_add, Multiset.count_sum']
  simp [Multiset.count_replicate, Ne.symm (Fin.succ_ne_zero t), Fin.succ_inj]

/-- Row-delta contribution of a multiset `M` at active removable row `r`. -/
def rowPosDelta (lam rho : YoungDiagram)
    (M : Multiset (Fin ((removableRows lam rho).card + 1))) (r : ℕ) : ℕ :=
  ∑ t : Fin (removableRows lam rho).card, if remRowAt lam rho t = r then M.count t.succ else 0
theorem rowPosDelta_def (lam rho : YoungDiagram)
    (M : Multiset (Fin ((removableRows lam rho).card + 1))) (r : ℕ) : rowPosDelta lam rho M r =
    ∑ t : Fin (removableRows lam rho).card,
      if remRowAt lam rho t = r then M.count t.succ else 0 := by rfl

@[simp] theorem rowPosDelta_remRowAt (lam rho : YoungDiagram)
    (M : Multiset (Fin ((removableRows lam rho).card + 1)))
    (t : Fin (removableRows lam rho).card) :
    rowPosDelta lam rho M (remRowAt lam rho t) = M.count t.succ := by
  rw [rowPosDelta_def, Finset.sum_eq_single t (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦
    (hb ((remRowAt lam rho).injective h)).elim) (fun ht ↦ (ht (Finset.mem_univ t)).elim)]; simp

theorem rowPosDelta_of_notMem {lam rho : YoungDiagram}
    (M : Multiset (Fin ((removableRows lam rho).card + 1))) {r : ℕ}
    (hr : r ∉ removableRows lam rho) : rowPosDelta lam rho M r = 0 :=
  Finset.sum_eq_zero fun t _ ↦ ite_eq_right_iff.mpr fun h ↦
    (hr (h ▸ Finset.orderEmbOfFin_mem (removableRows lam rho) rfl t)).elim

private theorem rowPosDelta_le_inf {lam rho : YoungDiagram} (h : PrimalCompatible lam rho)
    {M : Multiset (Fin ((removableRows lam rho).card + 1))}
    (hcap : ∀ t, M.count t.succ ≤ remRowCap lam rho t) (r : ℕ) :
    (lam ⊔ rho).rowLen (r + 1) + rowPosDelta lam rho M r ≤ (lam ⊓ rho).rowLen r := by
  by_cases hr : r ∈ removableRows lam rho
  · obtain ⟨t, rfl⟩ := exists_remRowAt_of_mem hr; rw [rowPosDelta_remRowAt]
    have hc := hcap t; rw [remRowCap_def] at hc
    have hp := primalCompatible_iff.mp h (remRowAt lam rho t); rw [← rowLen_sup, ← rowLen_inf] at hp
    omega
  · rw [rowPosDelta_of_notMem M hr, add_zero]
    simpa [rowLen_sup, rowLen_inf] using primalCompatible_iff.mp h r

private theorem sum_removableRows_eq_sum_fin {M : Type*} [AddCommMonoid M]
    (lam rho : YoungDiagram) (f : ℕ → M) :
    ∑ r ∈ removableRows lam rho, f r =
      ∑ t : Fin (removableRows lam rho).card, f (remRowAt lam rho t) :=
  (Finset.sum_bij (fun t _ ↦ remRowAt lam rho t)
    (fun t _ ↦ Finset.orderEmbOfFin_mem (removableRows lam rho) rfl t)
    (fun _ _ _ _ h ↦ (remRowAt lam rho).injective h)
    (fun _ hr ↦ let ⟨t, ht⟩ := exists_remRowAt_of_mem hr; ⟨t, Finset.mem_univ t, ht⟩)
    (fun _ _ ↦ rfl)).symm

private theorem card_remMultiset_of_both_interlacedBy {lam rho μ : YoungDiagram}
    (h1 : lam.InterlacedBy μ) (h2 : rho.InterlacedBy μ) :
    (remMultiset lam rho μ).card = (lam ⊓ rho).card - μ.card := by
  have hb := both_interlacedBy_iff.mp ⟨h1, h2⟩
  have hcol := YoungDiagram.colLen_le_of_le (le_inf h1.le h2.le) 0
  rw [remMultiset_def, Multiset.card_sum]; simp only [Multiset.card_replicate]
  rw [← sum_removableRows_eq_sum_fin lam rho (fun r ↦ (lam ⊓ rho).rowLen r - μ.rowLen r),
    YoungDiagram.card_eq_sum_range_rowLen (lam ⊓ rho) le_rfl,
    YoungDiagram.card_eq_sum_range_rowLen μ hcol, ← sum_sub_of_le _ fun r _ ↦ (hb r).2,
    removableRows_def]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_
  rw [Finset.mem_filter] at hnot; have := not_and.mp hnot hr; have := hb r; omega

private theorem card_addMultiset_of_interlacedBy_both {lam rho ν : YoungDiagram}
    (h1 : ν.InterlacedBy lam) (h2 : ν.InterlacedBy rho) :
    (addMultiset lam rho ν).card = ν.card - (lam ⊔ rho).card := by
  have hb := interlacedBy_both_iff.mp ⟨h1, h2⟩
  let N := max (ν.colLen 0) ((lam ⊔ rho).colLen 0) + 1
  rw [addMultiset_def, Multiset.card_add, Multiset.card_replicate, Multiset.card_sum]
  simp only [Multiset.card_replicate]
  rw [← sum_removableRows_eq_sum_fin lam rho
      (fun r ↦ ν.rowLen (r + 1) - (lam ⊔ rho).rowLen (r + 1)),
    YoungDiagram.card_eq_sum_range_rowLen ν (by omega : ν.colLen 0 ≤ N),
    YoungDiagram.card_eq_sum_range_rowLen (lam ⊔ rho) (by omega : (lam ⊔ rho).colLen 0 ≤ N),
    ← sum_sub_of_le _ fun r _ ↦ (hb r).2, Finset.sum_range_succ', add_comm]
  congr 1; refine Finset.sum_subset (fun r hr ↦ ?_) (fun r _ hnot ↦ ?_)
  · have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have := YoungDiagram.colLen_le_of_le (inf_le_sup (a := lam) (b := rho)) 0
    rw [Finset.mem_range]; omega
  · rw [mem_removableRows, not_lt, ← rowLen_inf, ← rowLen_sup] at hnot
    have := hb r; have := hb (r + 1); omega

private def decodeRemMultiset {lam rho : YoungDiagram} (h : PrimalCompatible lam rho)
    (R : Multiset (Fin ((removableRows lam rho).card + 1)))
    (hcap : ∀ t, R.count t.succ ≤ remRowCap lam rho t) : YoungDiagram :=
  ofRowLensNat ((lam ⊓ rho).colLen 0) (fun r ↦ (lam ⊓ rho).rowLen r - rowPosDelta lam rho R r)
    (fun r hr ↦ by simp [YoungDiagram.rowLen_eq_zero_of_colLen_le hr])
    (antitone_nat_of_succ_le fun r ↦ by
      have := YoungDiagram.rowLen_le_of_le (inf_le_sup (a := lam) (b := rho)) (r + 1)
      have := rowPosDelta_le_inf h hcap r; omega)

private theorem decodeRemMultiset_mem_downSet {lam rho : YoungDiagram}
    (h : PrimalCompatible lam rho) (R : Multiset (Fin ((removableRows lam rho).card + 1)))
    (h0 : (0 : Fin ((removableRows lam rho).card + 1)) ∉ R)
    (hcap : ∀ t, R.count t.succ ≤ remRowCap lam rho t) :
    decodeRemMultiset h R hcap ∈ downSet lam rho R.card ∧
      remMultiset lam rho (decodeRemMultiset h R hcap) = R := by
  set μ := decodeRemMultiset h R hcap
  have hrow : ∀ r, μ.rowLen r = (lam ⊓ rho).rowLen r - rowPosDelta lam rho R r :=
    rowLen_ofRowLensNat _ _ _ _
  have hb : lam.InterlacedBy μ ∧ rho.InterlacedBy μ :=
    both_interlacedBy_iff.mpr fun r ↦ by rw [hrow r]; have := rowPosDelta_le_inf h hcap r; omega
  have hrem : remMultiset lam rho μ = R := by
    conv_rhs => rw [eq_succMultiset_of_notMem_zero h0]
    rw [remMultiset_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1; dsimp; rw [hrow, rowPosDelta_remRowAt]
    have := rowPosDelta_le_inf h hcap (remRowAt lam rho t); rw [rowPosDelta_remRowAt] at this; omega
  have hcard : μ.card + R.card = (lam ⊓ rho).card := by
    have hle : μ.card ≤ (lam ⊓ rho).card :=
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (le_inf hb.1.le hb.2.le))
    have hc := card_remMultiset_of_both_interlacedBy hb.1 hb.2; rw [hrem] at hc; omega
  exact ⟨mem_downSet.mpr ⟨hb.1, hb.2, hcard⟩, hrem⟩

private theorem decodeRemMultiset_remMultiset {lam rho μ : YoungDiagram}
    (h : PrimalCompatible lam rho) (h1 : lam.InterlacedBy μ) (h2 : rho.InterlacedBy μ)
    (hcap : ∀ t, (remMultiset lam rho μ).count t.succ ≤ remRowCap lam rho t) :
    decodeRemMultiset h (remMultiset lam rho μ) hcap = μ := by
  apply YoungDiagram.rowLen_injective; ext r
  have hb := both_interlacedBy_iff.mp ⟨h1, h2⟩ r
  simp only [decodeRemMultiset, rowLen_ofRowLensNat]
  by_cases hr : r ∈ removableRows lam rho
  · obtain ⟨t, rfl⟩ := exists_remRowAt_of_mem hr
    rw [rowPosDelta_remRowAt, count_remMultiset_succ, ← rowLen_inf]; have := hb.2; omega
  · rw [rowPosDelta_of_notMem _ hr, Nat.sub_zero]
    rw [mem_removableRows, not_lt, ← rowLen_inf, ← rowLen_sup] at hr; omega

private theorem count_remMultiset_succ_le {lam rho μ : YoungDiagram} (h1 : lam.InterlacedBy μ)
    (h2 : rho.InterlacedBy μ) (t : Fin (removableRows lam rho).card) :
    (remMultiset lam rho μ).count t.succ ≤ remRowCap lam rho t := by
  rw [count_remMultiset_succ, remRowCap_apply]
  have := (both_interlacedBy_iff.mp ⟨h1, h2⟩ (remRowAt lam rho t)).1; rw [rowLen_sup] at this; omega

/-- Canonical bijection between `downSet lam rho j` and capacity-bounded multisets of size `j`
on `{1, ..., d}` (`Fin (d + 1)` omitting `0`). -/
def remMultisetEquiv {lam rho : YoungDiagram} (h : PrimalCompatible lam rho) (j : ℕ) :
    {μ // μ ∈ downSet lam rho j} ≃
      {R : Multiset (Fin ((removableRows lam rho).card + 1)) //
        R.card = j ∧ (0 : Fin ((removableRows lam rho).card + 1)) ∉ R ∧
          ∀ t, R.count t.succ ≤ remRowCap lam rho t} where
  toFun μ := ⟨remMultiset lam rho μ.1, by
    obtain ⟨h1, h2, hcard⟩ := mem_downSet.mp μ.2
    exact ⟨by rw [card_remMultiset_of_both_interlacedBy h1 h2]; omega,
      zero_notMem_remMultiset _ _ _, count_remMultiset_succ_le h1 h2⟩⟩
  invFun R := ⟨decodeRemMultiset h R.1 R.2.2.2, by
    simpa only [R.2.1] using (decodeRemMultiset_mem_downSet h R.1 R.2.2.1 R.2.2.2).1⟩
  left_inv μ := Subtype.ext <| by
    obtain ⟨h1, h2, _⟩ := mem_downSet.mp μ.2
    exact decodeRemMultiset_remMultiset h h1 h2 (count_remMultiset_succ_le h1 h2)
  right_inv R := Subtype.ext (decodeRemMultiset_mem_downSet h R.1 R.2.2.1 R.2.2.2).2

private def addRowDelta (lam rho : YoungDiagram)
    (S : Multiset (Fin ((removableRows lam rho).card + 1))) : ℕ → ℕ
  | 0 => S.count 0
  | r + 1 => rowPosDelta lam rho S r

private def decodeAddMultiset {lam rho : YoungDiagram} (h : PrimalCompatible lam rho)
    (S : Multiset (Fin ((removableRows lam rho).card + 1)))
    (hcap : ∀ t, S.count t.succ ≤ remRowCap lam rho t) : YoungDiagram :=
  ofRowLensNat ((lam ⊔ rho).colLen 0 + 1)
    (fun r ↦ (lam ⊔ rho).rowLen r + addRowDelta lam rho S r)
    (fun r hr ↦ by
      rcases r with _ | r; · omega
      have h1 : (lam ⊔ rho).rowLen (r + 1) = 0 :=
        YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
      have h2 : r ∉ removableRows lam rho := fun hmem ↦ by
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
        have := YoungDiagram.colLen_le_of_le (inf_le_sup (a := lam) (b := rho)) 0; omega
      simp [addRowDelta, h1, rowPosDelta_of_notMem S h2])
    (antitone_nat_of_succ_le fun r ↦ by
      simp only [addRowDelta]
      have := YoungDiagram.rowLen_le_of_le (inf_le_sup (a := lam) (b := rho)) r
      have := rowPosDelta_le_inf h hcap r; omega)

private theorem decodeAddMultiset_mem_upSet {lam rho : YoungDiagram}
    (h : PrimalCompatible lam rho) (S : Multiset (Fin ((removableRows lam rho).card + 1)))
    (hcap : ∀ t, S.count t.succ ≤ remRowCap lam rho t) :
    decodeAddMultiset h S hcap ∈ upSet lam rho S.card ∧
      addMultiset lam rho (decodeAddMultiset h S hcap) = S := by
  set ν := decodeAddMultiset h S hcap
  have hrow : ∀ r, ν.rowLen r = (lam ⊔ rho).rowLen r + addRowDelta lam rho S r :=
    rowLen_ofRowLensNat _ _ _ _
  have hb : ν.InterlacedBy lam ∧ ν.InterlacedBy rho :=
    interlacedBy_both_iff.mpr fun r ↦ by
      rw [hrow (r + 1), hrow r]; simp only [addRowDelta]
      exact ⟨rowPosDelta_le_inf h hcap r, Nat.le_add_right _ _⟩
  have hadd : addMultiset lam rho ν = S := by
    conv_rhs => rw [eq_replicate_zero_add_succMultiset S]
    rw [addMultiset_def, hrow 0]; simp only [addRowDelta, Nat.add_sub_cancel_left]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hrow (remRowAt lam rho t + 1)]; simp [addRowDelta, rowPosDelta_remRowAt]
  have hcard : ν.card = (lam ⊔ rho).card + S.card := by
    have hle : (lam ⊔ rho).card ≤ ν.card :=
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (sup_le hb.1.le hb.2.le))
    have hc := card_addMultiset_of_interlacedBy_both hb.1 hb.2; rw [hadd] at hc; omega
  exact ⟨mem_upSet.mpr ⟨hb.1, hb.2, hcard⟩, hadd⟩

/-- Canonical bijection between `upSet lam rho k` and capacity-bounded multisets of size `k`
on `{0, ..., d}` (`Fin (d + 1)`). -/
def addMultisetEquiv {lam rho : YoungDiagram} (h : PrimalCompatible lam rho) (k : ℕ) :
    {ν // ν ∈ upSet lam rho k} ≃
      {S : Multiset (Fin ((removableRows lam rho).card + 1)) //
        S.card = k ∧ ∀ t, S.count t.succ ≤ remRowCap lam rho t} where
  toFun ν := ⟨addMultiset lam rho ν.1, by
    obtain ⟨h1, h2, hcard⟩ := mem_upSet.mp ν.2
    refine ⟨by rw [card_addMultiset_of_interlacedBy_both h1 h2]; omega, fun t ↦ ?_⟩
    rw [count_addMultiset_succ, remRowCap_apply]
    have := (interlacedBy_both_iff.mp ⟨h1, h2⟩ (remRowAt lam rho t)).1
    rw [rowLen_inf] at this; omega⟩
  invFun S := ⟨decodeAddMultiset h S.1 S.2.2, by
    simpa only [S.2.1] using (decodeAddMultiset_mem_upSet h S.1 S.2.2).1⟩
  left_inv ν := Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun r ↦ by
    obtain ⟨h1, h2, _⟩ := mem_upSet.mp ν.2; have hb := interlacedBy_both_iff.mp ⟨h1, h2⟩
    simp only [decodeAddMultiset, rowLen_ofRowLensNat]; rcases r with _ | r
    · simp only [addRowDelta, count_addMultiset_zero, ← rowLen_sup]; have := (hb 0).2; omega
    · simp only [addRowDelta]; by_cases hr : r ∈ removableRows lam rho
      · obtain ⟨t, rfl⟩ := exists_remRowAt_of_mem hr
        rw [rowPosDelta_remRowAt, count_addMultiset_succ, ← rowLen_sup]
        have := (hb (remRowAt lam rho t + 1)).2; omega
      · rw [rowPosDelta_of_notMem _ hr, add_zero]
        rw [mem_removableRows, not_lt, ← rowLen_inf, ← rowLen_sup] at hr
        have := (hb r).1; have := (hb (r + 1)).2; omega
  right_inv S := Subtype.ext (decodeAddMultiset_mem_upSet h S.1 S.2.2).2
@[simp] theorem addMultisetEquiv_apply_val {lam rho : YoungDiagram} (h : PrimalCompatible lam rho)
    (k : ℕ) (ν : {ν // ν ∈ upSet lam rho k}) :
    (addMultisetEquiv h k ν).1 = addMultiset lam rho ν.1 := by rfl

/-- Under `PrimalCompatible lam rho`, `(downSet lam rho 1).card` equals `(removableRows).card`. -/
theorem card_downSet_one {lam rho : YoungDiagram} (h : PrimalCompatible lam rho) :
    (downSet lam rho 1).card = (removableRows lam rho).card := by
  rw [← Fintype.card_coe, ← Fintype.card_fin (removableRows lam rho).card]
  refine Fintype.card_congr ((remMultisetEquiv h 1).trans
    { toFun := fun R ↦ (Multiset.card_eq_one.mp R.2.1).choose.pred fun h0 ↦ R.2.2.1 <| by
        have hx := (Multiset.card_eq_one.mp R.2.1).choose_spec; rw [hx, h0]; simp
      invFun := fun t ↦ ⟨{t.succ}, by simp, by simp [Ne.symm (Fin.succ_ne_zero t)], fun s ↦ by
        by_cases hst : s = t
        · subst hst; rw [Multiset.count_singleton_self]; exact remRowCap_pos lam rho s
        · simp [Fin.succ_inj.not.mpr hst]⟩
      left_inv := fun R ↦ Subtype.ext <| by
        dsimp; rw [Fin.succ_pred]; exact (Multiset.card_eq_one.mp R.2.1).choose_spec.symm
      right_inv := fun t ↦ Fin.succ_inj.mp <| by
        dsimp; rw [Fin.succ_pred]; exact Multiset.singleton_inj.mp
          (Multiset.card_eq_one.mp (Multiset.card_singleton t.succ)).choose_spec.symm })

/-- Under `PrimalCompatible lam rho`, `(upSet lam rho 1).card` equals `d + 1`. -/
theorem card_upSet_one {lam rho : YoungDiagram} (h : PrimalCompatible lam rho) :
    (upSet lam rho 1).card = (removableRows lam rho).card + 1 := by
  rw [← Fintype.card_coe, ← Fintype.card_fin ((removableRows lam rho).card + 1)]
  refine Fintype.card_congr ((addMultisetEquiv h 1).trans
    { toFun := fun S ↦ (Multiset.card_eq_one.mp S.2.1).choose
      invFun := fun x ↦ ⟨{x}, by simp, fun s ↦ by
        by_cases hs : x = s.succ
        · subst hs; rw [Multiset.count_singleton_self]; exact remRowCap_pos lam rho s
        · simp [Ne.symm hs]⟩
      left_inv := fun S ↦ Subtype.ext (Multiset.card_eq_one.mp S.2.1).choose_spec.symm
      right_inv := fun x ↦ Multiset.singleton_inj.mp
        (Multiset.card_eq_one.mp (Multiset.card_singleton x)).choose_spec.symm })

/-- Canonical bijection between `downSetUpTo lam rho k` and capacity-bounded multisets of size
`≤ k` on `{1, ..., d}`. -/
def remMultisetUpToEquiv {lam rho : YoungDiagram} (h : PrimalCompatible lam rho) (k : ℕ) :
    {μ // μ ∈ downSetUpTo lam rho k} ≃
      {R : Multiset (Fin ((removableRows lam rho).card + 1)) //
        R.card ≤ k ∧ (0 : Fin ((removableRows lam rho).card + 1)) ∉ R ∧
          ∀ t, R.count t.succ ≤ remRowCap lam rho t} where
  toFun μ := ⟨remMultiset lam rho μ.1, by
    obtain ⟨h1, h2, hcard⟩ := mem_downSetUpTo_iff_card.mp μ.2
    exact ⟨by rw [card_remMultiset_of_both_interlacedBy h1 h2]; omega,
      zero_notMem_remMultiset _ _ _, count_remMultiset_succ_le h1 h2⟩⟩
  invFun R := ⟨decodeRemMultiset h R.1 R.2.2.2, by
    have hm := mem_downSet.mp (decodeRemMultiset_mem_downSet h R.1 R.2.2.1 R.2.2.2).1
    have hle := R.2.1; exact mem_downSetUpTo_iff_card.mpr ⟨hm.1, hm.2.1, by omega⟩⟩
  left_inv μ := Subtype.ext <| by
    obtain ⟨h1, h2, _⟩ := mem_downSetUpTo_iff_card.mp μ.2
    exact decodeRemMultiset_remMultiset h h1 h2 (count_remMultiset_succ_le h1 h2)
  right_inv R := Subtype.ext (decodeRemMultiset_mem_downSet h R.1 R.2.2.1 R.2.2.2).2
@[simp] theorem remMultisetUpToEquiv_apply_val {lam rho : YoungDiagram}
    (h : PrimalCompatible lam rho) (k : ℕ) (μ : {μ // μ ∈ downSetUpTo lam rho k}) :
    (remMultisetUpToEquiv h k μ).1 = remMultiset lam rho μ.1 := by rfl

theorem rowLen_succ_of_mem_upSet_of_notMem {lam rho ν : YoungDiagram} {k r : ℕ}
    (hν : ν ∈ upSet lam rho k) (hr : r ∉ removableRows lam rho) :
    ν.rowLen (r + 1) = max (lam.rowLen (r + 1)) (rho.rowLen (r + 1)) := by
  obtain ⟨h1, h2, _⟩ := mem_upSet.mp hν; have hb := interlacedBy_both_iff.mp ⟨h1, h2⟩
  rw [mem_removableRows, not_lt] at hr
  have := (hb r).1; have := (hb (r + 1)).2; rw [rowLen_inf] at *; rw [rowLen_sup] at *; omega

/-! ### Row Insertion Bijection `F^row` and `rowGrowthRules` -/

/-- Multiset-level row insertion bijection `R ↦ R + replicate (k - |R|) 0`. -/
def rowInsertBij {d : ℕ} (cap : Fin d → ℕ) (k : ℕ) :
    {R : Multiset (Fin (d + 1)) //
      R.card ≤ k ∧ (0 : Fin (d + 1)) ∉ R ∧ ∀ t, R.count t.succ ≤ cap t} ≃
      {S : Multiset (Fin (d + 1)) // S.card = k ∧ ∀ t, S.count t.succ ≤ cap t} where
  toFun R := ⟨R.1 + Multiset.replicate (k - R.1.card) 0, by
    have hle := R.2.1
    exact ⟨by simp; omega, fun t ↦ by
      simpa [Multiset.count_replicate, Ne.symm (Fin.succ_ne_zero t)] using R.2.2.2 t⟩⟩
  invFun S := ⟨S.1.filter (· ≠ 0),
    le_trans (Multiset.card_le_card (Multiset.filter_le _ _)) (le_of_eq S.2.1),
    by simp, fun t ↦ by simpa [Multiset.count_filter, Fin.succ_ne_zero] using S.2.2 t⟩
  left_inv R := Subtype.ext <| by
    dsimp; ext y; simp only [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases hy0 : y = 0
    · subst hy0; simp [Multiset.count_eq_zero.mpr R.2.2.1]
    · simp [hy0, Ne.symm hy0]
  right_inv S := Subtype.ext <| by
    dsimp; ext x; refine Fin.cases ?_ (fun t ↦ ?_) x
    · have hpart := Multiset.filter_add_not (· ≠ (0 : Fin (d + 1))) S.1
      have h0 : S.1.filter (fun y ↦ ¬ y ≠ 0) = Multiset.replicate (S.1.count 0) 0 := by
        ext y; refine Fin.cases (by simp)
          (fun s ↦ by simp [Multiset.count_replicate, Ne.symm (Fin.succ_ne_zero s)]) y
      have hc := congrArg Multiset.card hpart
      rw [Multiset.card_add, h0, Multiset.card_replicate, S.2.1] at hc
      set c := (S.1.filter (· ≠ 0)).card
      rw [Multiset.count_add, Multiset.count_filter, ite_eq_right_iff.mpr fun h ↦ (h rfl).elim,
        zero_add, Multiset.count_replicate_self]; omega
    · simp [Multiset.count_replicate, Ne.symm (Fin.succ_ne_zero t), Fin.succ_ne_zero]

/-- Empty equivalence between `downSetUpTo lam rho k` and `upSet lam rho k` when incompatible. -/
def emptyRuleEquiv {lam rho : YoungDiagram} (h : ¬ PrimalCompatible lam rho) (k : ℕ) :
    {μ // μ ∈ downSetUpTo lam rho k} ≃ {ν // ν ∈ upSet lam rho k} :=
  let hd := downSetUpTo_eq_empty_of_not_primalCompatible h k
  let hu := upSet_eq_empty_of_not_primalCompatible h k
  { toFun := fun x ↦ False.elim (Finset.notMem_empty x.1 (hd ▸ x.2))
    invFun := fun y ↦ False.elim (Finset.notMem_empty y.1 (hu ▸ y.2))
    left_inv := fun x ↦ False.elim (Finset.notMem_empty x.1 (hd ▸ x.2))
    right_inv := fun y ↦ False.elim (Finset.notMem_empty y.1 (hu ▸ y.2)) }

/-- Local growth rules `F^row` induced by row insertion. -/
def rowGrowthRules : LocalGrowthRules where
  rule lam rho k :=
    if h : PrimalCompatible lam rho then
      ((remMultisetUpToEquiv h k).trans (rowInsertBij (remRowCap lam rho) k)).trans
        (addMultisetEquiv h k).symm
    else emptyRuleEquiv h k

theorem addMultiset_rowGrowthRules {lam rho μ : YoungDiagram} {k : ℕ}
    (hμ : μ ∈ downSetUpTo lam rho k) :
    addMultiset lam rho (rowGrowthRules.rule lam rho k ⟨μ, hμ⟩).1 =
      remMultiset lam rho μ + Multiset.replicate (k - (remMultiset lam rho μ).card) 0 := by
  have h := downSetUpTo_nonempty_iff.mp ⟨μ, hμ⟩
  have hrule : rowGrowthRules.rule lam rho k ⟨μ, hμ⟩ = (addMultisetEquiv h k).symm
      (rowInsertBij (remRowCap lam rho) k (remMultisetUpToEquiv h k ⟨μ, hμ⟩)) := by
    dsimp [rowGrowthRules]; split_ifs; rfl
  rw [hrule]; exact congrArg Subtype.val ((addMultisetEquiv h k).apply_symm_apply _)

@[simp, grind =] theorem rowLen_rowGrowthRules_zero {lam rho μ : YoungDiagram} {k : ℕ}
    (hμ : μ ∈ downSetUpTo lam rho k) :
    (rowGrowthRules.rule lam rho k ⟨μ, hμ⟩).1.rowLen 0 =
      max (lam.rowLen 0) (rho.rowLen 0) + (k - ((lam ⊓ rho).card - μ.card)) := by
  obtain ⟨h1, h2, _⟩ := mem_downSetUpTo_iff_card.mp hμ
  obtain ⟨hν1, hν2, _⟩ := mem_upSet.mp (rowGrowthRules.rule lam rho k ⟨μ, hμ⟩).2
  have hb := (interlacedBy_both_iff.mp ⟨hν1, hν2⟩ 0).2; rw [rowLen_sup] at hb
  have hc := congrArg (Multiset.count 0) (addMultiset_rowGrowthRules hμ)
  rw [count_addMultiset_zero, Multiset.count_add, count_remMultiset_zero, zero_add,
    Multiset.count_replicate_self, card_remMultiset_of_both_interlacedBy h1 h2] at hc; omega

@[simp, grind =] theorem rowLen_rowGrowthRules_succ {lam rho μ : YoungDiagram} {k : ℕ}
    (hμ : μ ∈ downSetUpTo lam rho k) (r : ℕ) :
    (rowGrowthRules.rule lam rho k ⟨μ, hμ⟩).1.rowLen (r + 1) =
      max (lam.rowLen (r + 1)) (rho.rowLen (r + 1)) +
        (min (lam.rowLen r) (rho.rowLen r) - μ.rowLen r) := by
  obtain ⟨h1, h2, _⟩ := mem_downSetUpTo_iff_card.mp hμ
  obtain ⟨hν1, hν2, _⟩ := mem_upSet.mp (rowGrowthRules.rule lam rho k ⟨μ, hμ⟩).2
  by_cases hr : r ∈ removableRows lam rho
  · obtain ⟨t, rfl⟩ := exists_remRowAt_of_mem hr
    have hc := congrArg (Multiset.count t.succ) (addMultiset_rowGrowthRules hμ)
    rw [count_addMultiset_succ, Multiset.count_add, count_remMultiset_succ,
      Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ (Fin.succ_ne_zero t h.symm).elim,
      add_zero] at hc
    have hb1 := (interlacedBy_both_iff.mp ⟨hν1, hν2⟩ (remRowAt lam rho t + 1)).2
    rw [rowLen_sup] at hb1; omega
  · rw [rowLen_succ_of_mem_upSet_of_notMem (rowGrowthRules.rule lam rho k ⟨μ, hμ⟩).2 hr]
    rw [mem_removableRows, not_lt] at hr
    have hμr := both_interlacedBy_iff.mp ⟨h1, h2⟩ r; rw [rowLen_sup, rowLen_inf] at hμr; omega

/-- Row insertion local growth rules `F^row` are symmetric (`Remark 2.9`). -/
theorem rowGrowthRules_isSymmetric : rowGrowthRules.IsSymmetric := by
  rw [LocalGrowthRules.isSymmetric_iff]; intro lam rho k μ hμ
  apply YoungDiagram.rowLen_injective; ext r; rcases r with _ | r
  · rw [rowLen_rowGrowthRules_zero, rowLen_rowGrowthRules_zero, max_comm, inf_comm]
  · rw [rowLen_rowGrowthRules_succ, rowLen_rowGrowthRules_succ, max_comm, min_comm]

end Papers.arxiv_2404_04014
