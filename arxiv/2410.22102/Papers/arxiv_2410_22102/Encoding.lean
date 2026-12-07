module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpitha P. Bharathi, Monaldo Mastrolilli,
   "Ideal Membership Problem for Boolean Minority and Dual Discriminator", arXiv:2410.22102,
   https://arxiv.org/abs/2410.22102, DOI: https://doi.org/10.1137/23m1556010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22102.RawMonom
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Sparse Polynomials and Canonical CSP / IMP Encodings

Building on `Papers.arxiv_2410_22102.RawMonom`, this module defines canonical sparse multivariate
polynomials `RawPoly` over `ℚ` (sorted in strictly decreasing `MonomialOrder.degLex` order),
proves polynomial-time computability and algebraic soundness of sparse polynomial arithmetic, and
equips `MvPolynomial (Fin n) ℚ`, finite polynomial bases, ideal membership certificates, `CSP(Γ)`
instances, and `IMP(Γ)` / `IMP_d(Γ)` inputs with canonical injective binary encodings `↪ List Bool`
for `CslibFrontier`'s deterministic multi-tape Turing machine complexity framework.

## Main definitions

* `Papers.arxiv_2410_22102.RawPoly`, `Papers.arxiv_2410_22102.encRawPoly`,
  `Papers.arxiv_2410_22102.mvPolyToRaw`, `Papers.arxiv_2410_22102.rawToMvPoly`,
  `Papers.arxiv_2410_22102.rawPolyCoeff`, `Papers.arxiv_2410_22102.rawPolyAdd`,
  `Papers.arxiv_2410_22102.rawPolySub`, `Papers.arxiv_2410_22102.rawPolySmul`,
  `Papers.arxiv_2410_22102.rawPolyMonomMul`: canonical sparse polynomial calculus over `ℚ`.
* `Papers.arxiv_2410_22102.encMvPoly`, `Papers.arxiv_2410_22102.encPolyBasis`,
  `Papers.arxiv_2410_22102.encBasisOut`, `Papers.arxiv_2410_22102.encMembershipCert`,
  `Papers.arxiv_2410_22102.encCertOut`, `Papers.arxiv_2410_22102.encInstance`,
  `Papers.arxiv_2410_22102.encIMPInput`, `Papers.arxiv_2410_22102.encIMPdInput`: canonical
  injective binary encodings for Gröbner bases, certificates, CSP instances, and IMP problems.

## Main results

* `Papers.arxiv_2410_22102.mvPolyToRaw_rawToMvPoly` and
  `Papers.arxiv_2410_22102.rawToMvPoly_mvPolyToRaw`: exact bijection between canonical `RawPoly`
  values and `MvPolynomial (Fin n) ℚ`.
* `Papers.arxiv_2410_22102.polytime_rawPolyAdd`, `Papers.arxiv_2410_22102.polytime_rawPolySub`,
  `Papers.arxiv_2410_22102.polytime_rawPolySmul`,
  `Papers.arxiv_2410_22102.polytime_rawPolyMonomMul`,
  `Papers.arxiv_2410_22102.polytime_canonBasis`: multi-tape Turing machine polynomial-time
  certificates for sparse polynomial and basis manipulation.
* `Papers.arxiv_2410_22102.length_encInstance_poly_numVars`: the encoded length of a `CSP(Γ)`
  instance `C` satisfies `C.numVars ≤ (encInstance Γ C).length` and is bounded by a fixed
  polynomial in `C.numVars`.
* `Papers.arxiv_2410_22102.impd_mem_P_of_cert_finder`: any polynomial-time bounded-degree
  membership certificate finder places `IMPd Γ d` in `Cslib.Complexity.P (encIMPdInput Γ d)`.
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial Turing.MultiTapeTM PaperLib PaperLib.MonomialOrder
open scoped _root_.MonomialOrder

/-! ### Raw sparse polynomials (`RawPoly := List (RawMonom × ℚ)`) -/

section RawPolynomials

/-- Canonical sparse multivariate polynomial over `ℚ`, stored as a list of `(monomial, coeff)`
pairs with nonzero coefficients sorted in strictly decreasing `degLex` order. -/
abbrev RawPoly : Type := List (RawMonom × ℚ)

/-- Binary encoding of `RawPoly`. -/
abbrev encRawPoly : RawPoly ↪ List Bool := encList (encPair encRawMonom encRat)

/-- Canonical well-formedness predicate on `RawPoly` for `n` variables. -/
@[expose]
def RawPoly.WF (n : ℕ) (p : RawPoly) : Prop :=
  (∀ t ∈ p, RawMonom.WF n t.1 ∧ t.2 ≠ 0) ∧
    p.Pairwise (fun t₁ t₂ ↦ rawMonomLt t₂.1 t₁.1 = true)

/-- Interpret a `RawPoly` as an element of `MvPolynomial (Fin n) ℚ`. -/
@[expose]
noncomputable def rawToMvPoly (n : ℕ) (p : RawPoly) : MvPolynomial (Fin n) ℚ :=
  (p.map fun t ↦ monomial (rawToMonom n t.1) t.2).sum

/-- `rawToMvPoly` of the empty term list is `0`. -/
theorem rawToMvPoly_nil (n : ℕ) : rawToMvPoly n [] = 0 := rfl

/-- `rawToMvPoly` splits a head term `(t :: ts)` into `monomial (rawToMonom n t.1) t.2 + ...`. -/
theorem rawToMvPoly_cons (n : ℕ) (t : RawMonom × ℚ) (ts : RawPoly) :
    rawToMvPoly n (t :: ts) = monomial (rawToMonom n t.1) t.2 + rawToMvPoly n ts := by
  simp [rawToMvPoly]

/-- `rawToMvPoly` of a single term `[t]`. -/
theorem rawToMvPoly_singleton (n : ℕ) (t : RawMonom × ℚ) :
    rawToMvPoly n [t] = monomial (rawToMonom n t.1) t.2 := by
  simp [rawToMvPoly]

/-- `rawToMvPoly` of `[([], 1)]` is `1`. -/
theorem rawToMvPoly_const_one (n : ℕ) : rawToMvPoly n [([], (1 : ℚ))] = 1 := by
  simp [rawToMvPoly, rawToMonom_nil]

/-- `rawToMvPoly` distributes over list concatenation. -/
theorem rawToMvPoly_append (n : ℕ) (p₁ p₂ : RawPoly) :
    rawToMvPoly n (p₁ ++ p₂) = rawToMvPoly n p₁ + rawToMvPoly n p₂ := by
  simp [rawToMvPoly]

/-- `rawToMvPoly` turns `List.flatten` into a list sum. -/
theorem rawToMvPoly_flatten (n : ℕ) (ps : List RawPoly) :
    rawToMvPoly n ps.flatten = (ps.map (rawToMvPoly n)).sum := by
  simp only [rawToMvPoly, List.map_flatten, List.sum_flatten, List.map_map]
  rfl

/-- Sum-of-monomials characterization of `rawToMvPoly`. -/
theorem rawToMvPoly_eq_sum_map (n : ℕ) (p : RawPoly) :
    rawToMvPoly n p = (p.map fun t ↦ monomial (rawToMonom n t.1) t.2).sum := rfl

/-- Extract the coefficient of raw monomial `m` in a sparse polynomial `p`. -/
@[expose]
def rawPolyCoeff (p : RawPoly) (m : RawMonom) : ℚ :=
  match p.find? (fun t ↦ decide (t.1 = m)) with
  | none => 0
  | some t => t.2

/-- Nonzero `rawPolyCoeff p m` implies `(m, rawPolyCoeff p m) ∈ p`. -/
theorem mem_of_rawPolyCoeff_ne_zero {p : RawPoly} {m : RawMonom} (h : rawPolyCoeff p m ≠ 0) :
    (m, rawPolyCoeff p m) ∈ p := by
  dsimp only [rawPolyCoeff] at h ⊢
  cases hf : p.find? (fun t ↦ decide (t.1 = m)) with
  | none => simp [hf] at h
  | some t =>
    have hm : t.1 = m := by simpa using List.find?_some hf
    simpa [hf, ← hm] using List.mem_of_find?_eq_some hf

/-- Every term `t ∈ p` in a well-formed `RawPoly` has nonzero `rawPolyCoeff p t.1 = t.2`. -/
theorem rawPolyCoeff_of_mem {n : ℕ} {p : RawPoly} (hp : RawPoly.WF n p) {t : RawMonom × ℚ}
    (ht : t ∈ p) : rawPolyCoeff p t.1 = t.2 ∧ t.2 ≠ 0 := by
  have hnd : p.Pairwise (fun a b ↦ a.1 ≠ b.1) :=
    hp.2.imp fun hlt heq ↦ by rw [heq, rawMonomLt_irrefl] at hlt; cases hlt
  dsimp only [rawPolyCoeff]
  cases hf : p.find? (fun s ↦ decide (s.1 = t.1)) with
  | none =>
    have := (List.find?_eq_none.1 hf) t ht
    simp at this
  | some s =>
    have hsm : s ∈ p := List.mem_of_find?_eq_some hf
    have hse : s.1 = t.1 := by simpa using List.find?_some hf
    have hst : s = t := by
      suffices ∀ {l : RawPoly}, l.Pairwise (fun a b ↦ a.1 ≠ b.1) → s ∈ l → t ∈ l → s = t from
        this hnd hsm ht
      intro l hl hs ht'
      induction l with
      | nil => cases hs
      | cons a l ih =>
        rw [List.pairwise_cons] at hl
        rcases List.mem_cons.1 hs with rfl | hs' <;> rcases List.mem_cons.1 ht' with rfl | ht''
        · rfl
        · exact absurd hse (hl.1 t ht'')
        · exact absurd hse.symm (hl.1 s hs')
        · exact ih hl.2 hs' ht''
    subst hst
    exact ⟨rfl, (hp.1 s hsm).2⟩

/-- Insert a `(monomial, coeff)` pair into a list in decreasing `rawMonomLt` order without altering
any coefficients. -/
@[expose]
def insertDescTerm (l : RawPoly) (t : RawMonom × ℚ) : RawPoly :=
  l.filter (fun s ↦ rawMonomLt t.1 s.1) ++ t :: l.filter (fun s ↦ !rawMonomLt t.1 s.1)

/-- Sort a list of `(monomial, coeff)` pairs in decreasing `rawMonomLt` order. -/
@[expose]
def sortDescRawPoly (l : RawPoly) : RawPoly :=
  l.foldl insertDescTerm []

private theorem perm_insertDescTerm (l : RawPoly) (t : RawMonom × ℚ) :
    (insertDescTerm l t).Perm (t :: l) :=
  List.perm_middle.trans
    ((List.filter_append_perm (fun s : RawMonom × ℚ ↦ rawMonomLt t.1 s.1) l).cons t)

/-- Membership in `insertDescTerm l t`. -/
theorem mem_insertDescTerm_iff {l : RawPoly} {t s : RawMonom × ℚ} :
    s ∈ insertDescTerm l t ↔ s = t ∨ s ∈ l := by
  simpa using (perm_insertDescTerm l t).mem_iff

/-- `sortDescRawPoly` returns a strictly decreasingly sorted permutation of any monomial-distinct
term list. -/
theorem sortDescRawPoly_spec (l : RawPoly) (hnd : l.Pairwise fun a b ↦ a.1 ≠ b.1) :
    (sortDescRawPoly l).Perm l ∧
      (sortDescRawPoly l).Pairwise (fun a b ↦ rawMonomLt b.1 a.1 = true) := by
  have hstep : ∀ (acc : RawPoly) (t : RawMonom × ℚ),
      acc.Pairwise (fun a b ↦ rawMonomLt b.1 a.1 = true) →
      (∀ s ∈ acc, s.1 ≠ t.1) →
      (insertDescTerm acc t).Pairwise (fun a b ↦ rawMonomLt b.1 a.1 = true) := by
    intro acc t hpw hne
    have hgt : ∀ s ∈ acc, !rawMonomLt t.1 s.1 = true → rawMonomLt s.1 t.1 = true := by
      intro s hs hnot
      rcases rawMonomLt_trichotomy s.1 t.1 with h | heq | h
      · exact h
      · exact absurd heq (hne s hs)
      · simp [h] at hnot
    dsimp only [insertDescTerm]
    rw [List.pairwise_append]
    refine ⟨hpw.filter _, List.pairwise_cons.2
      ⟨fun s hs ↦ hgt s (List.mem_filter.1 hs).1 (List.mem_filter.1 hs).2, hpw.filter _⟩,
      fun a ha b hb ↦ ?_⟩
    have hat : rawMonomLt t.1 a.1 = true := (List.mem_filter.1 ha).2
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact hat
    · exact rawMonomLt_trans (hgt b (List.mem_filter.1 hb').1 (List.mem_filter.1 hb').2) hat
  have haux : ∀ (rest acc : RawPoly),
      acc.Pairwise (fun a b ↦ rawMonomLt b.1 a.1 = true) →
      rest.Pairwise (fun a b ↦ a.1 ≠ b.1) →
      (∀ s ∈ acc, ∀ t ∈ rest, s.1 ≠ t.1) →
      (rest.foldl insertDescTerm acc).Perm (acc ++ rest) ∧
        (rest.foldl insertDescTerm acc).Pairwise (fun a b ↦ rawMonomLt b.1 a.1 = true) := by
    intro rest
    induction rest with
    | nil =>
      intro acc hpw _ _
      simp [hpw]
    | cons t ts ih =>
      intro acc hpw hr hdisj
      obtain ⟨ht_ts, hts⟩ := List.pairwise_cons.1 hr
      have hins_perm := perm_insertDescTerm acc t
      obtain ⟨hp, hq⟩ := ih (insertDescTerm acc t)
        (hstep acc t hpw fun s hs ↦ hdisj s hs t List.mem_cons_self)
        hts
        (fun s hs u hu ↦ by
          rcases List.mem_cons.1 (hins_perm.mem_iff.1 hs) with rfl | hsa
          · exact ht_ts u hu
          · exact hdisj s hsa u (List.mem_cons_of_mem t hu))
      refine ⟨hp.trans ((hins_perm.append_right ts).trans
        (by simpa using List.perm_middle.symm)), hq⟩
  simpa [sortDescRawPoly] using haux l [] .nil hnd (by simp)

/-- Polynomial-time computability of `sortDescRawPoly`. -/
theorem polytime_sortDescRawPoly :
    ComputableInPolyTime sortDescRawPoly encRawPoly encRawPoly := by
  let encT := encPair encRawMonom encRat
  have hstep : ComputableInPolyTime (fun p : RawPoly × (RawMonom × ℚ) ↦ insertDescTerm p.1 p.2)
      (encPair encRawPoly encT) encRawPoly := by
    have hcmp1 : ComputableInPolyTime
        (fun q : (RawMonom × ℚ) × (RawMonom × ℚ) ↦ rawMonomLt q.1.1 q.2.1)
        (encPair encT encT) encBool :=
      polytime_rawMonomLt.comp
        ((ComputableInPolyTime.fst encT encT).fst'.prod
          (ComputableInPolyTime.snd encT encT).fst')
    have hf1 := ComputableInPolyTime.filterWith hcmp1
      (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
    have hf2 := ComputableInPolyTime.filterWith (ComputableInPolyTime.bool_not.comp hcmp1)
      (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
    exact (ComputableInPolyTime.listAppend encT).comp
      (hf1.prod ((ComputableInPolyTime.cons encT).comp
        ((ComputableInPolyTime.snd _ _).prod hf2)))
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (step := fun (_ : Bool) ↦ insertDescTerm)
    (ComputableInPolyTime.const false) ComputableInPolyTime.id'
    (ComputableInPolyTime.const [])
    (hstep.comp ((ComputableInPolyTime.fst (encPair encBool encRawPoly) encT).snd'.prod
      (ComputableInPolyTime.snd _ _)))
    (growth := fun l ↦ 2 * (encRawPoly l).length + 1)
    (by
      have hlen := (ComputableInPolyTime.id' (encIn := encRawPoly)).polyBounded_length
      exact ((PolyBounded.const 2).mul hlen).add (.const 1))
    (fun l st t htl ↦ ?_)
  have htlen : (encT t).length ≤ (encRawPoly l).length :=
    SizedListEncoding.length_elem_le l t htl
  have hpart := length_encList_filter_partition encT
    (fun s : RawMonom × ℚ ↦ rawMonomLt t.1 s.1)
    (fun s : RawMonom × ℚ ↦ !rawMonomLt t.1 s.1)
    (fun s ↦ by cases rawMonomLt t.1 s.1 <;> rfl) st
  dsimp only [encRawPoly, encT, insertDescTerm] at htlen hpart ⊢
  simp only [encList_append, List.length_append, encList_cons, length_frame]
  omega

/-- Canonical conversion from `MvPolynomial (Fin n) ℚ` to `RawPoly`. -/
@[expose]
noncomputable def mvPolyToRaw {n : ℕ} (f : MvPolynomial (Fin n) ℚ) : RawPoly :=
  sortDescRawPoly (f.support.toList.map fun α ↦ (monomToRaw α, f.coeff α))

/-- `mvPolyToRaw 0` is `[]`. -/
@[simp]
theorem mvPolyToRaw_zero (n : ℕ) : mvPolyToRaw (0 : MvPolynomial (Fin n) ℚ) = [] := by
  simp [mvPolyToRaw, sortDescRawPoly]

/-- Encoded bit-length lower bound when appending one term to a `RawPoly`. -/
theorem length_encRawPoly_append_singleton (rs : RawPoly) (t : RawMonom × ℚ) :
    (encRawPoly rs).length + 1 + (encPair encRawMonom encRat t).length ≤
      (encRawPoly (rs ++ [t])).length + 1 := by
  simp only [encRawPoly, encList_append, List.length_append, encList_cons, encList_nil,
    length_frame]
  omega

/-- `mvPolyToRaw f` is canonically well-formed. -/
theorem mvPolyToRaw_wf {n : ℕ} (f : MvPolynomial (Fin n) ℚ) : RawPoly.WF n (mvPolyToRaw f) := by
  let raw := f.support.toList.map fun α ↦ (monomToRaw α, f.coeff α)
  have hnd : raw.Pairwise (fun a b ↦ a.1 ≠ b.1) := by
    rw [List.pairwise_map]
    refine (Finset.nodup_toList f.support).imp fun hne heq ↦ hne ?_
    simpa using congrArg (rawToMonom n) heq
  obtain ⟨hperm, hpw⟩ := sortDescRawPoly_spec raw hnd
  refine ⟨fun t ht ↦ ?_, hpw⟩
  obtain ⟨α, hα, rfl⟩ := List.mem_map.1 (hperm.mem_iff.1 ht)
  exact ⟨monomToRaw_wf α, mem_support_iff.1 (Finset.mem_toList.1 hα)⟩

/-- Left inverse: `rawToMvPoly n (mvPolyToRaw f) = f`. -/
@[simp]
theorem rawToMvPoly_mvPolyToRaw {n : ℕ} (f : MvPolynomial (Fin n) ℚ) :
    rawToMvPoly n (mvPolyToRaw f) = f := by
  let raw := f.support.toList.map fun α ↦ (monomToRaw α, f.coeff α)
  have hnd : raw.Pairwise (fun a b ↦ a.1 ≠ b.1) := by
    rw [List.pairwise_map]
    exact (Finset.nodup_toList f.support).imp fun hne heq ↦
      hne (by simpa using congrArg (rawToMonom n) heq)
  obtain ⟨hperm, _⟩ := sortDescRawPoly_spec raw hnd
  dsimp only [mvPolyToRaw]
  rw [rawToMvPoly, (hperm.map _).sum_eq]
  simp only [raw, List.map_map, Function.comp_def, rawToMonom_monomToRaw, Finset.sum_map_toList]
  exact support_sum_monomial_coeff f

/-- Coefficient formula for a canonically well-formed `RawPoly`. -/
theorem coeff_rawToMvPoly_of_wf {n : ℕ} {p : RawPoly}
    (hp : RawPoly.WF n p) (α : Fin n →₀ ℕ) :
    (rawToMvPoly n p).coeff α =
      match p.find? (fun t ↦ decide (t.1 = monomToRaw α)) with
      | none => 0
      | some t => t.2 := by
  induction p with
  | nil => simp [rawToMvPoly]
  | cons t ts ih =>
    obtain ⟨hmem, hpw⟩ := hp
    obtain ⟨ht_gt, hts_pw⟩ := List.pairwise_cons.1 hpw
    have ht_wf : RawMonom.WF n t.1 := (hmem t List.mem_cons_self).1
    have hts_wf : RawPoly.WF n ts := ⟨fun s hs ↦ hmem s (List.mem_cons_of_mem t hs), hts_pw⟩
    have hcadd : (rawToMvPoly n (t :: ts)).coeff α =
        (monomial (rawToMonom n t.1) t.2).coeff α + (rawToMvPoly n ts).coeff α := by
      simp [rawToMvPoly]
    rw [hcadd, ih hts_wf, coeff_monomial, List.find?_cons]
    by_cases heq : rawToMonom n t.1 = α
    · subst heq
      rw [monomToRaw_rawToMonom ht_wf, ite_eq_left rfl]
      have hnone : ts.find? (fun s ↦ decide (s.1 = t.1)) = none :=
        List.find?_eq_none.2 fun s hs ↦ by
          simp only [decide_eq_true_eq]
          intro hst
          have := ht_gt s hs
          rw [hst, rawMonomLt_irrefl] at this
          cases this
      simp [hnone]
    · have hne_raw : t.1 ≠ monomToRaw α := fun h ↦
        heq (by rw [h, rawToMonom_monomToRaw])
      simp [heq, hne_raw]

/-- `rawPolyCoeff p m` agrees with `(rawToMvPoly n p).coeff (rawToMonom n m)` on well-formed inputs.
-/
theorem rawPolyCoeff_spec {n : ℕ} {p : RawPoly} {m : RawMonom}
    (hp : RawPoly.WF n p) (hm : RawMonom.WF n m) :
    rawPolyCoeff p m = (rawToMvPoly n p).coeff (rawToMonom n m) := by
  have h := coeff_rawToMvPoly_of_wf hp (rawToMonom n m)
  rw [monomToRaw_rawToMonom hm] at h
  exact h.symm

/-- Polynomial-time computability of `rawPolyCoeff`. -/
theorem polytime_rawPolyCoeff :
    ComputableInPolyTime (fun q : RawPoly × RawMonom ↦ rawPolyCoeff q.1 q.2)
      (encPair encRawPoly encRawMonom) encRat := by
  let encT := encPair encRawMonom encRat
  have hfind : ComputableInPolyTime
      (fun q : RawPoly × RawMonom ↦ q.1.find? fun t ↦ decide (t.1 = q.2))
      (encPair encRawPoly encRawMonom) (encOption encT) :=
    ComputableInPolyTime.findWith
      ((ComputableInPolyTime.snd encRawMonom encT).fst'.decide_eq'
        (ComputableInPolyTime.fst encRawMonom encT))
      (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
  refine ((ComputableInPolyTime.optionGetDWithInput hfind
      (ComputableInPolyTime.const (([], (0 : ℚ)) : RawMonom × ℚ))).snd').of_enc_eq
    fun ⟨p, m⟩ ↦ ?_
  dsimp only [rawPolyCoeff]
  cases p.find? (fun t ↦ decide (t.1 = m)) <;> rfl

private theorem eq_of_pairwise_rawMonomGt {p₁ p₂ : RawPoly}
    (h₁ : p₁.Pairwise fun a b ↦ rawMonomLt b.1 a.1 = true)
    (h₂ : p₂.Pairwise fun a b ↦ rawMonomLt b.1 a.1 = true)
    (hmem : ∀ t, t ∈ p₁ ↔ t ∈ p₂) : p₁ = p₂ := by
  induction p₁ generalizing p₂ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons b _ => exact absurd ((hmem b).2 List.mem_cons_self) (by simp)
  | cons a as ih =>
    cases p₂ with
    | nil => exact absurd ((hmem a).1 List.mem_cons_self) (by simp)
    | cons b bs =>
      obtain ⟨ha, has⟩ := List.pairwise_cons.1 h₁
      obtain ⟨hb, hbs⟩ := List.pairwise_cons.1 h₂
      have hab : a = b := by
        rcases List.mem_cons.1 ((hmem a).1 List.mem_cons_self) with rfl | habs
        · rfl
        · rcases List.mem_cons.1 ((hmem b).2 List.mem_cons_self) with h | hbas
          · exact h.symm
          · have := rawMonomLt_trans (ha b hbas) (hb a habs)
            rw [rawMonomLt_irrefl] at this
            cases this
      subst hab
      congr 1
      refine ih has hbs fun t ↦ ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
      · rcases List.mem_cons.1 ((hmem t).1 (List.mem_cons_of_mem a ht)) with rfl | htb
        · have := ha t ht; rw [rawMonomLt_irrefl] at this; cases this
        · exact htb
      · rcases List.mem_cons.1 ((hmem t).2 (List.mem_cons_of_mem a ht)) with rfl | hta
        · have := hb t ht; rw [rawMonomLt_irrefl] at this; cases this
        · exact hta

/-- Right inverse on canonical `RawPoly`: `mvPolyToRaw (rawToMvPoly n p) = p`. -/
theorem mvPolyToRaw_rawToMvPoly {n : ℕ} {p : RawPoly} (hp : RawPoly.WF n p) :
    mvPolyToRaw (rawToMvPoly n p) = p := by
  set f := rawToMvPoly n p
  refine eq_of_pairwise_rawMonomGt (mvPolyToRaw_wf f).2 hp.2 fun ⟨m, q⟩ ↦ ?_
  let raw := f.support.toList.map fun α ↦ (monomToRaw α, f.coeff α)
  have hnd : raw.Pairwise (fun a b ↦ a.1 ≠ b.1) := by
    rw [List.pairwise_map]
    exact (Finset.nodup_toList f.support).imp fun hne heq ↦
      hne (by simpa using congrArg (rawToMonom n) heq)
  obtain ⟨hperm, _⟩ := sortDescRawPoly_spec raw hnd
  change (m, q) ∈ sortDescRawPoly raw ↔ (m, q) ∈ p
  rw [hperm.mem_iff]
  simp only [raw, List.mem_map, Finset.mem_toList, mem_support_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨α, hne, rfl, rfl⟩
    have hc := coeff_rawToMvPoly_of_wf hp α
    change f.coeff α = _ at hc
    cases hf : p.find? (fun t ↦ decide (t.1 = monomToRaw α)) with
    | none => rw [hf] at hc; exact absurd hc hne
    | some t =>
      rw [hf] at hc
      have htm : t ∈ p := List.mem_of_find?_eq_some hf
      have hteq : t.1 = monomToRaw α :=
        of_decide_eq_true (List.find?_some (p := fun s : RawMonom × ℚ ↦
          decide (s.1 = monomToRaw α)) hf)
      rcases t with ⟨tm, tq⟩
      dsimp at hteq hc
      subst hteq hc
      exact htm
  · intro hmp
    obtain ⟨hm_wf, hq_ne⟩ := hp.1 (m, q) hmp
    have huniq : p.find? (fun t ↦ decide (t.1 = m)) = some (m, q) := by
      cases hf : p.find? (fun t ↦ decide (t.1 = m)) with
      | none =>
        have := List.find?_eq_none.1 hf (m, q) hmp
        simp at this
      | some t =>
        have htm : t ∈ p := List.mem_of_find?_eq_some hf
        have hteq : t.1 = m :=
          of_decide_eq_true (List.find?_some (p := fun s : RawMonom × ℚ ↦ decide (s.1 = m)) hf)
        have hndp : p.Pairwise (fun a b ↦ a.1 ≠ b.1) :=
          hp.2.imp fun h heq ↦ by rw [heq, rawMonomLt_irrefl] at h; cases h
        have hpair : ∀ {l : RawPoly}, l.Pairwise (fun a b ↦ a.1 ≠ b.1) →
            t ∈ l → (m, q) ∈ l → t = (m, q) := by
          intro l hl h1 h2
          induction l with
          | nil => cases h2
          | cons u us ih =>
            obtain ⟨hu, hus⟩ := List.pairwise_cons.1 hl
            rcases List.mem_cons.1 h1 with rfl | htus <;>
              rcases List.mem_cons.1 h2 with rfl | hmus
            · rfl
            · exact absurd hteq (hu _ hmus)
            · exact absurd hteq.symm (hu _ htus)
            · exact ih hus htus hmus
        exact congrArg some (hpair hndp htm hmp)
    have hcoeff : f.coeff (rawToMonom n m) = q := by
      have hc := coeff_rawToMvPoly_of_wf hp (rawToMonom n m)
      rw [monomToRaw_rawToMonom hm_wf, huniq] at hc
      exact hc
    exact ⟨rawToMonom n m, hcoeff ▸ hq_ne, monomToRaw_rawToMonom hm_wf, hcoeff⟩

/-- A canonical `RawPoly` evaluates to `0` if and only if it is empty (`[]`). -/
theorem rawToMvPoly_eq_zero_iff {n : ℕ} {p : RawPoly} (hp : RawPoly.WF n p) :
    rawToMvPoly n p = 0 ↔ p = [] := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, rawToMvPoly]⟩
  rw [← mvPolyToRaw_rawToMvPoly hp, h]
  simp [mvPolyToRaw, sortDescRawPoly]

/-- Leading monomial, leading coefficient, nonzeroness, and total degree of a nonempty canonical
`RawPoly` `(m, q) :: rest`. -/
theorem rawToMvPoly_cons_leading {n : ℕ} {m : RawMonom} {q : ℚ} {rest : RawPoly}
    (hp : RawPoly.WF n ((m, q) :: rest)) :
    rawToMvPoly n ((m, q) :: rest) ≠ 0 ∧
      _root_.MonomialOrder.degLex.degree (rawToMvPoly n ((m, q) :: rest)) = rawToMonom n m ∧
      _root_.MonomialOrder.degLex.leadingCoeff (rawToMvPoly n ((m, q) :: rest)) = q ∧
      (rawToMvPoly n ((m, q) :: rest)).totalDegree = m.length ∧
      ∀ α ∈ (rawToMvPoly n ((m, q) :: rest)).support,
        ∃ t ∈ (m, q) :: rest, α = rawToMonom n t.1 := by
  set f := rawToMvPoly n ((m, q) :: rest)
  have hm_wf : RawMonom.WF n m := (hp.1 (m, q) List.mem_cons_self).1
  have hq_ne : q ≠ 0 := (hp.1 (m, q) List.mem_cons_self).2
  have hf_ne : f ≠ 0 := fun h ↦ by cases (rawToMvPoly_eq_zero_iff hp).1 h
  have hsupp : ∀ α ∈ f.support, ∃ t ∈ (m, q) :: rest, α = rawToMonom n t.1 := by
    intro α hα
    have hne := mem_support_iff.1 hα
    have hc := coeff_rawToMvPoly_of_wf hp α
    cases hf : ((m, q) :: rest).find? (fun t ↦ decide (t.1 = monomToRaw α)) with
    | none => rw [hf] at hc; exact absurd hc hne
    | some t =>
      have htm := List.mem_of_find?_eq_some hf
      have hteq : t.1 = monomToRaw α :=
        of_decide_eq_true (List.find?_some (p := fun s : RawMonom × ℚ ↦
          decide (s.1 = monomToRaw α)) hf)
      exact ⟨t, htm, by rw [hteq, rawToMonom_monomToRaw]⟩
  have hcoeff_m : f.coeff (rawToMonom n m) = q := by
    have hc := coeff_rawToMvPoly_of_wf hp (rawToMonom n m)
    rw [monomToRaw_rawToMonom hm_wf] at hc
    simpa using hc
  have hdeg : _root_.MonomialOrder.degLex.degree f = rawToMonom n m := by
    refine _root_.MonomialOrder.degLex.toSyn.injective (le_antisymm ?_
      (_root_.MonomialOrder.degLex.le_degree (mem_support_iff.2 (hcoeff_m ▸ hq_ne))))
    refine _root_.MonomialOrder.degLex.degree_le_iff.2 fun α hα ↦ ?_
    obtain ⟨t, htm, rfl⟩ := hsupp α hα
    rcases List.mem_cons.1 htm with rfl | htr
    · exact le_rfl
    · have hgt : rawMonomLt t.1 m = true := (List.pairwise_cons.1 hp.2).1 t htr
      exact ((rawMonomLt_iff_degLex_lt (hp.1 t htm).1 hm_wf).1 hgt).le
  have hlc : _root_.MonomialOrder.degLex.leadingCoeff f = q := by
    rw [_root_.MonomialOrder.leadingCoeff, hdeg, hcoeff_m]
  have htd : f.totalDegree = m.length := by
    rw [← totalDegree_eq_degree_degLex_degree, hdeg, degree_rawToMonom hm_wf]
  exact ⟨hf_ne, hdeg, hlc, htd, hsupp⟩

/-- Zero polynomial as a canonical `RawPoly`. -/
@[expose]
def rawPolyZero : RawPoly := []

/-- Constant polynomial `C q` as a canonical `RawPoly`. -/
@[expose]
def rawPolyConst (q : ℚ) : RawPoly := if q = 0 then [] else [([], q)]

/-- Single-monomial polynomial `monomial m q` as a canonical `RawPoly`. -/
@[expose]
def rawPolyMonom (m : RawMonom) (q : ℚ) : RawPoly := if q = 0 then [] else [(m, q)]

/-- Scalar multiplication `c • p` on canonical `RawPoly`. -/
@[expose]
def rawPolySmul (c : ℚ) (p : RawPoly) : RawPoly :=
  if c = 0 then [] else p.map fun t ↦ (t.1, c * t.2)

/-- Negation `-p` on canonical `RawPoly`. -/
@[expose]
def rawPolyNeg (p : RawPoly) : RawPoly := p.map fun t ↦ (t.1, -t.2)

/-- Monomial-times-polynomial `c * X^m * p` on canonical `RawPoly`. -/
@[expose]
def rawPolyMonomMul (c : ℚ) (m : RawMonom) (p : RawPoly) : RawPoly :=
  if c = 0 then [] else p.map fun t ↦ (rawMonomMul m t.1, c * t.2)

/-- Canonical polynomial addition `p₁ + p₂` on `RawPoly`, performing at most one rational addition
per monomial (linear encoded bit-length growth). -/
@[expose]
def rawPolyAdd (p₁ p₂ : RawPoly) : RawPoly :=
  let upd₁ := p₁.map fun t ↦
    match p₂.find? (fun s ↦ decide (s.1 = t.1)) with
    | none => t
    | some s => (t.1, t.2 + s.2)
  let only₂ := p₂.filter fun s ↦ !(p₁.any fun t ↦ decide (t.1 = s.1))
  sortDescRawPoly ((upd₁ ++ only₂).filter fun t ↦ decide (t.2 ≠ 0))

/-- Canonical polynomial subtraction `p₁ - p₂` on `RawPoly`. -/
@[expose]
def rawPolySub (p₁ p₂ : RawPoly) : RawPoly := rawPolyAdd p₁ (rawPolyNeg p₂)

/-- `rawPolyConst 0 = []`. -/
theorem rawPolyConst_zero : rawPolyConst 0 = [] := rfl

/-- For `q ≠ 0`, `rawPolyConst q = [([], q)]`. -/
theorem rawPolyConst_of_ne {q : ℚ} (hq : q ≠ 0) : rawPolyConst q = [([], q)] := by
  simp [rawPolyConst, hq]

/-- Conditional form of `rawPolyConst`. -/
theorem rawPolyConst_eq_ite (q : ℚ) : rawPolyConst q = if q = 0 then [] else [([], q)] := rfl

/-- `rawPolyMonom m 0 = []`. -/
theorem rawPolyMonom_zero (m : RawMonom) : rawPolyMonom m 0 = [] := rfl

/-- For `q ≠ 0`, `rawPolyMonom m q = [(m, q)]`. -/
theorem rawPolyMonom_of_ne (m : RawMonom) {q : ℚ} (hq : q ≠ 0) : rawPolyMonom m q = [(m, q)] := by
  simp [rawPolyMonom, hq]

/-- Conditional form of `rawPolyMonom`. -/
theorem rawPolyMonom_eq_ite (m : RawMonom) (q : ℚ) :
    rawPolyMonom m q = if q = 0 then [] else [(m, q)] := rfl

/-- `rawPolySmul 0 p = []`. -/
theorem rawPolySmul_zero (p : RawPoly) : rawPolySmul 0 p = [] := rfl

/-- For `c ≠ 0`, `rawPolySmul c p` scales each coefficient by `c`. -/
theorem rawPolySmul_of_ne {c : ℚ} (hc : c ≠ 0) (p : RawPoly) :
    rawPolySmul c p = p.map (fun t ↦ (t.1, c * t.2)) := by
  simp [rawPolySmul, hc]

/-- Conditional form of `rawPolySmul`. -/
theorem rawPolySmul_eq_ite (c : ℚ) (p : RawPoly) :
    rawPolySmul c p = if c = 0 then [] else p.map (fun t ↦ (t.1, c * t.2)) := rfl

/-- Map form of `rawPolyNeg`. -/
theorem rawPolyNeg_eq_map (p : RawPoly) : rawPolyNeg p = p.map (fun t ↦ (t.1, -t.2)) := rfl

/-- `rawPolyMonomMul 0 m p = []`. -/
theorem rawPolyMonomMul_zero (m : RawMonom) (p : RawPoly) : rawPolyMonomMul 0 m p = [] := rfl

/-- For `c ≠ 0`, `rawPolyMonomMul c m p` multiplies each monomial by `m` and coeff by `c`. -/
theorem rawPolyMonomMul_of_ne {c : ℚ} (hc : c ≠ 0) (m : RawMonom) (p : RawPoly) :
    rawPolyMonomMul c m p = p.map (fun t ↦ (rawMonomMul m t.1, c * t.2)) := by
  simp [rawPolyMonomMul, hc]

/-- Conditional form of `rawPolyMonomMul`. -/
theorem rawPolyMonomMul_eq_ite (c : ℚ) (m : RawMonom) (p : RawPoly) :
    rawPolyMonomMul c m p =
      if c = 0 then [] else p.map (fun t ↦ (rawMonomMul m t.1, c * t.2)) := rfl

/-- Term-count bound `(rawPolyAdd p₁ p₂).length ≤ p₁.length + p₂.length`. -/
theorem length_rawPolyAdd_le (p₁ p₂ : RawPoly) :
    (rawPolyAdd p₁ p₂).length ≤ p₁.length + p₂.length := by
  have hi : ∀ (acc : RawPoly) t, (insertDescTerm acc t).length = acc.length + 1 :=
    fun acc t ↦ (perm_insertDescTerm acc t).length_eq
  have hl : ∀ ls : RawPoly, (sortDescRawPoly ls).length = ls.length := fun ls ↦ by
    have hf : ∀ (rs acc : RawPoly), (rs.foldl insertDescTerm acc).length =
        acc.length + rs.length := by
      intro rs; induction rs with
      | nil => intro acc; simp
      | cons r rs ihr => intro acc; simp only [List.foldl_cons, List.length_cons, ihr, hi]; omega
    simpa [sortDescRawPoly] using hf ls []
  dsimp only [rawPolyAdd]
  rw [hl]
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_append, List.length_map]
  exact Nat.add_le_add_left (List.length_filter_le _ _) _

/-- Well-formedness and evaluation of `rawPolyConst`. -/
theorem rawPolyConst_spec (n : ℕ) (q : ℚ) :
    RawPoly.WF n (rawPolyConst q) ∧ rawToMvPoly n (rawPolyConst q) = C q := by
  dsimp only [rawPolyConst]
  split_ifs with hq
  · subst hq; exact ⟨⟨by simp, .nil⟩, by simp [rawToMvPoly]⟩
  · refine ⟨⟨fun t ht ↦ ?_, by simp⟩, by simp [rawToMvPoly]; rfl⟩
    rw [List.mem_singleton.1 ht]
    exact ⟨⟨.nil, by simp⟩, hq⟩

/-- Well-formedness and evaluation of `rawPolyMonom`. -/
theorem rawPolyMonom_spec {n : ℕ} {m : RawMonom} (hm : RawMonom.WF n m) (q : ℚ) :
    RawPoly.WF n (rawPolyMonom m q) ∧
      rawToMvPoly n (rawPolyMonom m q) = monomial (rawToMonom n m) q := by
  dsimp only [rawPolyMonom]
  split_ifs with hq
  · subst hq; exact ⟨⟨by simp, .nil⟩, by simp [rawToMvPoly]⟩
  · refine ⟨⟨fun t ht ↦ ?_, by simp⟩, by simp [rawToMvPoly]⟩
    rw [List.mem_singleton.1 ht]
    exact ⟨hm, hq⟩

/-- Well-formedness and evaluation of `rawPolySmul`. -/
theorem rawPolySmul_spec {n : ℕ} (c : ℚ) {p : RawPoly} (hp : RawPoly.WF n p) :
    RawPoly.WF n (rawPolySmul c p) ∧
      rawToMvPoly n (rawPolySmul c p) = C c * rawToMvPoly n p := by
  dsimp only [rawPolySmul]
  split_ifs with hc
  · subst hc; exact ⟨⟨by simp, .nil⟩, by simp [rawToMvPoly]⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      exact ⟨(hp.1 s hs).1, mul_ne_zero hc (hp.1 s hs).2⟩
    · rw [List.pairwise_map]
      exact hp.2.imp id
    · induction p with
      | nil => simp [rawToMvPoly]
      | cons t ts ih =>
        have hts : RawPoly.WF n ts :=
          ⟨fun s hs ↦ hp.1 s (List.mem_cons_of_mem t hs), (List.pairwise_cons.1 hp.2).2⟩
        simp only [rawToMvPoly, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih hts, mul_add, C_mul_monomial]

/-- Well-formedness and evaluation of `rawPolyNeg`. -/
theorem rawPolyNeg_spec {n : ℕ} {p : RawPoly} (hp : RawPoly.WF n p) :
    RawPoly.WF n (rawPolyNeg p) ∧ rawToMvPoly n (rawPolyNeg p) = -rawToMvPoly n p := by
  dsimp only [rawPolyNeg]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact ⟨(hp.1 s hs).1, neg_ne_zero.2 (hp.1 s hs).2⟩
  · rw [List.pairwise_map]; exact hp.2.imp id
  · induction p with
    | nil => simp [rawToMvPoly]
    | cons t ts ih =>
      have hts : RawPoly.WF n ts :=
        ⟨fun s hs ↦ hp.1 s (List.mem_cons_of_mem t hs), (List.pairwise_cons.1 hp.2).2⟩
      simp only [rawToMvPoly, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih hts, map_neg, neg_add]

/-- Well-formedness and evaluation of `rawPolyMonomMul`. -/
theorem rawPolyMonomMul_spec {n : ℕ} (c : ℚ) {m : RawMonom} (hm : RawMonom.WF n m)
    {p : RawPoly} (hp : RawPoly.WF n p) :
    RawPoly.WF n (rawPolyMonomMul c m p) ∧
      rawToMvPoly n (rawPolyMonomMul c m p) =
        monomial (rawToMonom n m) c * rawToMvPoly n p := by
  dsimp only [rawPolyMonomMul]
  split_ifs with hc
  · subst hc; exact ⟨⟨by simp, .nil⟩, by simp [rawToMvPoly]⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      obtain ⟨hs_wf, hs_ne⟩ := hp.1 s hs
      exact ⟨(rawMonomMul_spec hm hs_wf).1, mul_ne_zero hc hs_ne⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab ↦ ?_) hp.2
      have ha_wf := (hp.1 a ha).1
      have hb_wf := (hp.1 b hb).1
      obtain ⟨hma_wf, _, hma_eq⟩ := rawMonomMul_spec hm ha_wf
      obtain ⟨hmb_wf, _, hmb_eq⟩ := rawMonomMul_spec hm hb_wf
      have hlt : toDegLex (rawToMonom n b.1) < toDegLex (rawToMonom n a.1) :=
        _root_.MonomialOrder.degLex_lt_iff.1 ((rawMonomLt_iff_degLex_lt hb_wf ha_wf).1 hab)
      rw [rawMonomLt_iff_degLex_lt hmb_wf hma_wf, hmb_eq, hma_eq,
        _root_.MonomialOrder.degLex_lt_iff, toDegLex_add, toDegLex_add,
        add_comm (toDegLex (rawToMonom n m)), add_comm (toDegLex (rawToMonom n m))]
      exact add_lt_add_left hlt (toDegLex (rawToMonom n m))
    · induction p with
      | nil => simp [rawToMvPoly]
      | cons t ts ih =>
        have ht_wf := (hp.1 t List.mem_cons_self).1
        have hts : RawPoly.WF n ts :=
          ⟨fun s hs ↦ hp.1 s (List.mem_cons_of_mem t hs), (List.pairwise_cons.1 hp.2).2⟩
        simp only [rawToMvPoly, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih hts, mul_add, (rawMonomMul_spec hm ht_wf).2.2, monomial_mul_monomial]

/-- Well-formedness and evaluation of `rawPolyAdd`. -/
theorem rawPolyAdd_spec {n : ℕ} {p₁ p₂ : RawPoly}
    (h₁ : RawPoly.WF n p₁) (h₂ : RawPoly.WF n p₂) :
    RawPoly.WF n (rawPolyAdd p₁ p₂) ∧
      rawToMvPoly n (rawPolyAdd p₁ p₂) = rawToMvPoly n p₁ + rawToMvPoly n p₂ := by
  let upd₁ := p₁.map fun t ↦
    match p₂.find? (fun s : RawMonom × ℚ ↦ decide (s.1 = t.1)) with
    | none => t
    | some s => (t.1, t.2 + s.2)
  let only₂ := p₂.filter fun s ↦ !(p₁.any fun t ↦ decide (t.1 = s.1))
  let comb := (upd₁ ++ only₂).filter fun t ↦ decide (t.2 ≠ 0)
  have hnd₁ : p₁.Pairwise (fun a b ↦ a.1 ≠ b.1) :=
    h₁.2.imp fun h heq ↦ by rw [heq, rawMonomLt_irrefl] at h; cases h
  have hnd₂ : p₂.Pairwise (fun a b ↦ a.1 ≠ b.1) :=
    h₂.2.imp fun h heq ↦ by rw [heq, rawMonomLt_irrefl] at h; cases h
  have hfst_upd : ∀ t : RawMonom × ℚ,
      (match p₂.find? (fun s : RawMonom × ℚ ↦ decide (s.1 = t.1)) with
       | none => t
       | some s => (t.1, t.2 + s.2)).1 = t.1 := by
    intro t
    cases p₂.find? (fun s : RawMonom × ℚ ↦ decide (s.1 = t.1)) <;> rfl
  have hnd_comb : comb.Pairwise (fun a b ↦ a.1 ≠ b.1) := by
    refine List.Pairwise.filter _
      (List.pairwise_append.2 ⟨?_, hnd₂.filter _, fun a ha b hb ↦ ?_⟩)
    · rw [List.pairwise_map]
      exact hnd₁.imp fun {u v} hne heq ↦
        hne ((hfst_upd u).symm.trans (heq.trans (hfst_upd v)))
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
      rw [hfst_upd]
      have hnot := (List.mem_filter.1 hb).2
      intro heq
      have hany : (p₁.any fun u ↦ decide (u.1 = b.1)) = true :=
        List.any_eq_true.2 ⟨t, ht, decide_eq_true heq⟩
      simp [hany] at hnot
  obtain ⟨hperm, hpw⟩ := sortDescRawPoly_spec comb hnd_comb
  have hwf : RawPoly.WF n (rawPolyAdd p₁ p₂) := by
    refine ⟨fun t ht ↦ ?_, hpw⟩
    have htc := List.mem_filter.1 (hperm.mem_iff.1 ht)
    refine ⟨?_, of_decide_eq_true htc.2⟩
    rcases List.mem_append.1 htc.1 with h1' | h2'
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h1'
      rw [hfst_upd]
      exact (h₁.1 u hu).1
    · exact (h₂.1 t (List.mem_filter.1 h2').1).1
  refine ⟨hwf, ?_⟩
  ext α
  have hcadd : (rawToMvPoly n p₁ + rawToMvPoly n p₂).coeff α =
      (rawToMvPoly n p₁).coeff α + (rawToMvPoly n p₂).coeff α := by simp
  rw [hcadd, coeff_rawToMvPoly_of_wf hwf, coeff_rawToMvPoly_of_wf h₁,
    coeff_rawToMvPoly_of_wf h₂]
  have hfind_uniq : ∀ {l : RawPoly}, l.Pairwise (fun a b ↦ a.1 ≠ b.1) →
      ∀ u ∈ l, u.1 = monomToRaw α →
        l.find? (fun s ↦ decide (s.1 = monomToRaw α)) = some u := by
    intro l hl u hu hueq
    induction l with
    | nil => cases hu
    | cons v vs ih =>
      obtain ⟨hv, hvs⟩ := List.pairwise_cons.1 hl
      rcases List.mem_cons.1 hu with rfl | hus
      · simp [hueq]
      · have hne : v.1 ≠ monomToRaw α := hueq ▸ hv u hus
        simp [hne, ih hvs hus]
  have hnd_add : (rawPolyAdd p₁ p₂).Pairwise (fun a b ↦ a.1 ≠ b.1) :=
    hwf.2.imp fun h heq ↦ by rw [heq, rawMonomLt_irrefl] at h; cases h
  cases hf1 : p₁.find? (fun t ↦ decide (t.1 = monomToRaw α)) with
  | some t₁ =>
    have ht₁_mem := List.mem_of_find?_eq_some hf1
    have ht₁_eq : t₁.1 = monomToRaw α :=
      of_decide_eq_true (List.find?_some (p := fun s : RawMonom × ℚ ↦
        decide (s.1 = monomToRaw α)) hf1)
    cases hf2 : p₂.find? (fun s ↦ decide (s.1 = monomToRaw α)) with
    | none =>
      have hf2' : p₂.find? (fun s ↦ decide (s.1 = t₁.1)) = none := ht₁_eq ▸ hf2
      have ht₁_ne : t₁.2 ≠ 0 := (h₁.1 t₁ ht₁_mem).2
      have hmem_add : t₁ ∈ rawPolyAdd p₁ p₂ := hperm.mem_iff.2 <|
        List.mem_filter.2 ⟨List.mem_append_left _ <|
          List.mem_map.2 ⟨t₁, ht₁_mem, by simp [hf2']⟩, decide_eq_true ht₁_ne⟩
      rw [hfind_uniq hnd_add t₁ hmem_add ht₁_eq, add_zero]
    | some t₂ =>
      have hf2' : p₂.find? (fun s ↦ decide (s.1 = t₁.1)) = some t₂ := ht₁_eq ▸ hf2
      by_cases hsum : t₁.2 + t₂.2 = 0
      · have hnone : (rawPolyAdd p₁ p₂).find? (fun s ↦ decide (s.1 = monomToRaw α)) = none :=
          List.find?_eq_none.2 fun u hu ↦ by
            simp only [decide_eq_true_eq]
            intro hueq
            have huc := List.mem_filter.1 (hperm.mem_iff.1 hu)
            have hunz : u.2 ≠ 0 := of_decide_eq_true huc.2
            rcases List.mem_append.1 huc.1 with h1' | h2'
            · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h1'
              rw [hfst_upd] at hueq
              have hvt : v = t₁ := by
                have := hfind_uniq hnd₁ v hv hueq
                rw [hf1] at this
                exact Option.some.inj this.symm
              subst hvt
              simp [hf2', hsum] at hunz
            · have hnot := (List.mem_filter.1 h2').2
              have hany : (p₁.any fun v ↦ decide (v.1 = u.1)) = true :=
                List.any_eq_true.2 ⟨t₁, ht₁_mem, decide_eq_true (ht₁_eq.trans hueq.symm)⟩
              simp [hany] at hnot
        simp [hnone, hsum]
      · have hmem_add : (t₁.1, t₁.2 + t₂.2) ∈ rawPolyAdd p₁ p₂ := hperm.mem_iff.2 <|
          List.mem_filter.2 ⟨List.mem_append_left _ <|
            List.mem_map.2 ⟨t₁, ht₁_mem, by simp [hf2']⟩, decide_eq_true hsum⟩
        rw [hfind_uniq hnd_add _ hmem_add ht₁_eq]
  | none =>
    have hnot1 : (p₁.any fun t ↦ decide (t.1 = monomToRaw α)) = false := by
      cases ha : p₁.any fun t ↦ decide (t.1 = monomToRaw α)
      · rfl
      · obtain ⟨t, ht, hteq⟩ := List.any_eq_true.1 ha
        have := List.find?_eq_none.1 hf1 t ht
        simp [hteq] at this
    cases hf2 : p₂.find? (fun s ↦ decide (s.1 = monomToRaw α)) with
    | none =>
      have hnone : (rawPolyAdd p₁ p₂).find? (fun s ↦ decide (s.1 = monomToRaw α)) = none :=
        List.find?_eq_none.2 fun u hu ↦ by
          simp only [decide_eq_true_eq]
          intro hueq
          rcases List.mem_append.1 (List.mem_filter.1 (hperm.mem_iff.1 hu)).1 with h1' | h2'
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h1'
            rw [hfst_upd] at hueq
            have := List.find?_eq_none.1 hf1 v hv
            simp [hueq] at this
          · have := List.find?_eq_none.1 hf2 u (List.mem_filter.1 h2').1
            simp [hueq] at this
      simp [hnone]
    | some t₂ =>
      have ht₂_mem := List.mem_of_find?_eq_some hf2
      have ht₂_eq : t₂.1 = monomToRaw α :=
        of_decide_eq_true (List.find?_some (p := fun s : RawMonom × ℚ ↦
          decide (s.1 = monomToRaw α)) hf2)
      have ht₂_ne : t₂.2 ≠ 0 := (h₂.1 t₂ ht₂_mem).2
      have hmem_add : t₂ ∈ rawPolyAdd p₁ p₂ := hperm.mem_iff.2 <|
        List.mem_filter.2 ⟨List.mem_append_right _ <|
          List.mem_filter.2 ⟨ht₂_mem, by simp [ht₂_eq, hnot1]⟩, decide_eq_true ht₂_ne⟩
      rw [hfind_uniq hnd_add t₂ hmem_add ht₂_eq, zero_add]

/-- Well-formedness and evaluation of `rawPolySub`. -/
theorem rawPolySub_spec {n : ℕ} {p₁ p₂ : RawPoly}
    (h₁ : RawPoly.WF n p₁) (h₂ : RawPoly.WF n p₂) :
    RawPoly.WF n (rawPolySub p₁ p₂) ∧
      rawToMvPoly n (rawPolySub p₁ p₂) = rawToMvPoly n p₁ - rawToMvPoly n p₂ := by
  dsimp only [rawPolySub]
  obtain ⟨hn_wf, hn_eq⟩ := rawPolyNeg_spec h₂
  obtain ⟨ha_wf, ha_eq⟩ := rawPolyAdd_spec h₁ hn_wf
  exact ⟨ha_wf, by rw [ha_eq, hn_eq, sub_eq_add_neg]⟩

/-- Encoded length upper bound for a `RawPoly` from term count, degree, and numerator/denominator
magnitude bounds. -/
theorem length_encRawPoly_of_bounds {n M d A B : ℕ} {p : RawPoly}
    (hlen : p.length ≤ M)
    (hterm : ∀ t ∈ p, RawMonom.WF n t.1 ∧ t.1.length ≤ d ∧ t.2.num.natAbs ≤ A ∧ t.2.den ≤ B) :
    (encRawPoly p).length ≤ M * (4 * d * (2 * n + 1) + 4 * A.size + 2 * B.size + 10) := by
  let b : ℕ := 2 * (d * (2 * n + 1)) + 1 + (2 * A.size + B.size + 3)
  have h1 : (encRawPoly p).length ≤ p.length * (2 * b + 1) :=
    length_encList_le (encPair encRawMonom encRat) p fun t ht ↦ by
      obtain ⟨hwf, hd, hA, hB⟩ := hterm t ht
      have hm : (encRawMonom t.1).length ≤ d * (2 * n + 1) :=
        (length_encRawMonom_le hwf).trans (Nat.mul_le_mul_right _ hd)
      have hr : (encRat t.2).length ≤ 2 * A.size + B.size + 3 :=
        length_encRat_le t.2 hA hB
      rw [length_encPair]
      dsimp only [b]
      omega
  refine h1.trans ((Nat.mul_le_mul_right _ hlen).trans ?_)
  refine Nat.mul_le_mul_left M ?_
  dsimp only [b]
  linarith

/-- Encoded length upper bound for `rawPolyAdd p₁ p₂`: bounded quadratically by the encoded lengths
of `p₁` and `p₂`. -/
theorem length_encRawPoly_add_le (p₁ p₂ : RawPoly) :
    (encRawPoly (rawPolyAdd p₁ p₂)).length ≤
      6 * (encRawPoly p₁).length + (6 * p₁.length + 1) * (encRawPoly p₂).length := by
  let encT := encPair encRawMonom encRat
  let upd₁ := p₁.map fun t ↦
    match p₂.find? (fun s ↦ decide (s.1 = t.1)) with
    | none => t
    | some s => (t.1, t.2 + s.2)
  let only₂ := p₂.filter fun s ↦ !(p₁.any fun t ↦ decide (t.1 = s.1))
  let comb := (upd₁ ++ only₂).filter fun t ↦ decide (t.2 ≠ 0)
  have hperm_len : ∀ l : RawPoly,
      (encRawPoly (sortDescRawPoly l)).length = (encRawPoly l).length := by
    have hins : ∀ acc t, (encRawPoly (insertDescTerm acc t)).length =
        (encRawPoly (t :: acc)).length := fun acc t ↦ by
      have hp := perm_insertDescTerm acc t
      have hmap := (hp.map (List.length ∘ frame ∘ encT)).sum_eq
      change ((insertDescTerm acc t).flatMap (frame ∘ encT)).length =
        ((t :: acc).flatMap (frame ∘ encT)).length
      rw [List.length_flatMap, List.length_flatMap]
      exact hmap
    have haux : ∀ rest acc, (encRawPoly (rest.foldl insertDescTerm acc)).length =
        (encRawPoly acc).length + (encRawPoly rest).length := by
      intro rest
      induction rest with
      | nil => intro acc; simp
      | cons t ts ih =>
        intro acc
        rw [List.foldl_cons, ih, hins]
        dsimp only [encRawPoly]
        simp only [encList_cons, List.length_append]
        omega
    intro l
    simpa [sortDescRawPoly] using haux l []
  have hupd : ∀ L : RawPoly, (encRawPoly (L.map fun t ↦
      match p₂.find? (fun s ↦ decide (s.1 = t.1)) with
      | none => t
      | some s => (t.1, t.2 + s.2))).length ≤
      6 * (encRawPoly L).length + 6 * L.length * (encRawPoly p₂).length := by
    intro L
    induction L with
    | nil => simp
    | cons t ts ih =>
      dsimp only [encRawPoly] at ih ⊢
      simp only [List.map_cons, encList_cons, List.length_append, length_frame,
        List.length_cons]
      have hmul : 6 * (ts.length + 1) * (encList (encPair encRawMonom encRat) p₂).length =
          6 * ts.length * (encList (encPair encRawMonom encRat) p₂).length +
            6 * (encList (encPair encRawMonom encRat) p₂).length := by ring
      rw [hmul]
      cases hf : p₂.find? (fun s ↦ decide (s.1 = t.1)) with
      | none => dsimp only; omega
      | some s =>
        have hs_mem := List.mem_of_find?_eq_some hf
        have hs_len : (encRat s.2).length ≤ (encList (encPair encRawMonom encRat) p₂).length :=
          (length_le_encPair_right encRawMonom encRat s).trans
            (SizedListEncoding.length_elem_le p₂ s hs_mem)
        have hadd := length_encRat_add_le t.2 s.2
        rw [length_encPair, length_encPair]
        dsimp only
        omega
  rw [show rawPolyAdd p₁ p₂ = sortDescRawPoly comb from rfl, hperm_len]
  have hflt : (encRawPoly comb).length ≤ (encRawPoly (upd₁ ++ only₂)).length :=
    length_encList_sublist encT List.filter_sublist
  have honly : (encRawPoly only₂).length ≤ (encRawPoly p₂).length :=
    length_encList_sublist encT List.filter_sublist
  have hu : (encRawPoly upd₁).length ≤
      6 * (encRawPoly p₁).length + 6 * p₁.length * (encRawPoly p₂).length := hupd p₁
  have happ : (encRawPoly (upd₁ ++ only₂)).length =
      (encRawPoly upd₁).length + (encRawPoly only₂).length := by
    dsimp only [encRawPoly]; rw [encList_append, List.length_append]
  have hmul : (6 * p₁.length + 1) * (encRawPoly p₂).length =
      6 * p₁.length * (encRawPoly p₂).length + (encRawPoly p₂).length := by ring
  rw [happ] at hflt
  rw [hmul]
  omega

/-- Polynomial-time computability of `rawPolyConst`. -/
theorem polytime_rawPolyConst :
    ComputableInPolyTime rawPolyConst encRat encRawPoly := by
  refine (ComputableInPolyTime.rat_isZero.ite
    (ComputableInPolyTime.const [])
    ((ComputableInPolyTime.cons (encPair encRawMonom encRat)).comp
      (((ComputableInPolyTime.const ([] : RawMonom)).prod ComputableInPolyTime.id').prod
        (ComputableInPolyTime.const [])))).of_enc_eq fun q ↦ ?_
  by_cases hq : q = 0 <;> simp [rawPolyConst, hq]

/-- Polynomial-time computability of `rawPolyMonom`. -/
theorem polytime_rawPolyMonom :
    ComputableInPolyTime (fun p : RawMonom × ℚ ↦ rawPolyMonom p.1 p.2)
      (encPair encRawMonom encRat) encRawPoly := by
  refine ((ComputableInPolyTime.rat_isZero.comp (ComputableInPolyTime.snd _ _)).ite
    (ComputableInPolyTime.const [])
    ((ComputableInPolyTime.cons (encPair encRawMonom encRat)).comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const [])))).of_enc_eq fun ⟨m, q⟩ ↦ ?_
  by_cases hq : q = 0 <;> simp [rawPolyMonom, hq]

/-- Polynomial-time computability of `rawPolySmul`. -/
theorem polytime_rawPolySmul :
    ComputableInPolyTime (fun p : ℚ × RawPoly ↦ rawPolySmul p.1 p.2)
      (encPair encRat encRawPoly) encRawPoly := by
  let encT := encPair encRawMonom encRat
  refine ((ComputableInPolyTime.rat_isZero.comp (ComputableInPolyTime.fst _ _)).ite
    (ComputableInPolyTime.const [])
    (ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.snd encRat encT).fst'.prod
        (ComputableInPolyTime.rat_mul'
          (ComputableInPolyTime.fst encRat encT)
          (ComputableInPolyTime.snd encRat encT).snd'))
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))).of_enc_eq fun ⟨c, p⟩ ↦ ?_
  by_cases hc : c = 0 <;> simp [rawPolySmul, hc]

/-- Polynomial-time computability of `rawPolyNeg`. -/
theorem polytime_rawPolyNeg :
    ComputableInPolyTime rawPolyNeg encRawPoly encRawPoly := by
  let encT := encPair encRawMonom encRat
  exact ComputableInPolyTime.mapWith
    ((ComputableInPolyTime.snd encBool encT).fst'.prod
      (ComputableInPolyTime.rat_neg' (ComputableInPolyTime.snd encBool encT).snd'))
    (ComputableInPolyTime.const false) ComputableInPolyTime.id'

/-- Polynomial-time computability of `rawPolyMonomMul`. -/
theorem polytime_rawPolyMonomMul :
    ComputableInPolyTime (fun p : (ℚ × RawMonom) × RawPoly ↦ rawPolyMonomMul p.1.1 p.1.2 p.2)
      (encPair (encPair encRat encRawMonom) encRawPoly) encRawPoly := by
  let encP := encPair encRat encRawMonom
  let encT := encPair encRawMonom encRat
  refine ((ComputableInPolyTime.rat_isZero.comp
      (ComputableInPolyTime.fst encP encRawPoly).fst').ite
    (ComputableInPolyTime.const [])
    (ComputableInPolyTime.mapWith
      ((polytime_rawMonomMul.comp
          ((ComputableInPolyTime.fst encP encT).snd'.prod
            (ComputableInPolyTime.snd encP encT).fst')).prod
        (ComputableInPolyTime.rat_mul'
          (ComputableInPolyTime.fst encP encT).fst'
          (ComputableInPolyTime.snd encP encT).snd'))
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))).of_enc_eq
    fun ⟨⟨c, m⟩, p⟩ ↦ ?_
  by_cases hc : c = 0 <;> simp [rawPolyMonomMul, hc]

/-- Polynomial-time computability of `rawPolyAdd`. -/
theorem polytime_rawPolyAdd :
    ComputableInPolyTime (fun p : RawPoly × RawPoly ↦ rawPolyAdd p.1 p.2)
      (encPair encRawPoly encRawPoly) encRawPoly := by
  let encT := encPair encRawMonom encRat
  have hupdStep : ComputableInPolyTime
      (fun q : RawPoly × (RawMonom × ℚ) ↦
        match q.1.find? (fun s ↦ decide (s.1 = q.2.1)) with
        | none => q.2
        | some s => (q.2.1, q.2.2 + s.2))
      (encPair encRawPoly encT) encT := by
    have hfind : ComputableInPolyTime
        (fun q : RawPoly × (RawMonom × ℚ) ↦ q.1.find? fun s ↦ decide (s.1 = q.2.1))
        (encPair encRawPoly encT) (encOption encT) :=
      ComputableInPolyTime.findWith
        ((ComputableInPolyTime.snd encT encT).fst'.decide_eq'
          (ComputableInPolyTime.fst encT encT).fst')
        (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
    have hisSome : ComputableInPolyTime
        (fun q : RawPoly × (RawMonom × ℚ) ↦ (q.1.find? fun s ↦ decide (s.1 = q.2.1)).isSome)
        (encPair encRawPoly encT) encBool :=
      ComputableInPolyTime.optionIsSome hfind
    have hget : ComputableInPolyTime
        (fun q : RawPoly × (RawMonom × ℚ) ↦
          (q.1.find? fun s ↦ decide (s.1 = q.2.1)).getD ([], 0))
        (encPair encRawPoly encT) encT :=
      ComputableInPolyTime.optionGetDWithInput hfind
        (ComputableInPolyTime.const (([], (0 : ℚ)) : RawMonom × ℚ))
    have qt := ComputableInPolyTime.snd encRawPoly encT
    refine (hisSome.ite
      (qt.fst'.prod (ComputableInPolyTime.rat_add' qt.snd' hget.snd'))
      qt).of_enc_eq fun ⟨p₂, t⟩ ↦ ?_
    cases p₂.find? (fun s ↦ decide (s.1 = t.1)) <;> rfl
  have hupd : ComputableInPolyTime
      (fun p : RawPoly × RawPoly ↦ p.1.map fun t ↦
        match p.2.find? (fun s ↦ decide (s.1 = t.1)) with
        | none => t
        | some s => (t.1, t.2 + s.2))
      (encPair encRawPoly encRawPoly) encRawPoly :=
    ComputableInPolyTime.mapWith hupdStep
      (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
  have honly : ComputableInPolyTime
      (fun p : RawPoly × RawPoly ↦ p.2.filter fun s ↦ !(p.1.any fun t ↦ decide (t.1 = s.1)))
      (encPair encRawPoly encRawPoly) encRawPoly :=
    ComputableInPolyTime.filterWith
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.anyWith
          ((ComputableInPolyTime.snd encT encT).fst'.decide_eq'
            (ComputableInPolyTime.fst encT encT).fst')
          (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  have hnz : ComputableInPolyTime (fun t : RawMonom × ℚ ↦ decide (t.2 ≠ 0)) encT encBool := by
    refine (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.rat_isZero.comp (ComputableInPolyTime.snd _ _))).of_enc_eq fun t ↦ ?_
    by_cases h : t.2 = 0 <;> simp [h]
  exact polytime_sortDescRawPoly.comp
    ((ComputableInPolyTime.filter hnz).comp
      ((ComputableInPolyTime.listAppend encT).comp (hupd.prod honly)))

/-- Polynomial-time computability of `rawPolySub`. -/
theorem polytime_rawPolySub :
    ComputableInPolyTime (fun p : RawPoly × RawPoly ↦ rawPolySub p.1 p.2)
      (encPair encRawPoly encRawPoly) encRawPoly :=
  polytime_rawPolyAdd.comp
    ((ComputableInPolyTime.fst _ _).prod
      (polytime_rawPolyNeg.comp (ComputableInPolyTime.snd _ _)))

end RawPolynomials

/-! ### Canonical binary encodings of polynomials, bases, certificates, CSPs, and IMP inputs -/

section CanonicalEncodings

/-- Canonical injective binary encoding of `MvPolynomial (Fin n) ℚ`. -/
@[expose]
noncomputable def encMvPoly (n : ℕ) : MvPolynomial (Fin n) ℚ ↪ List Bool where
  toFun f := encRawPoly (mvPolyToRaw f)
  inj' f₁ f₂ h := by
    have hraw : mvPolyToRaw f₁ = mvPolyToRaw f₂ := encRawPoly.injective h
    rw [← rawToMvPoly_mvPolyToRaw f₁, hraw, rawToMvPoly_mvPolyToRaw]

/-- For every canonically well-formed `p : RawPoly`, `encMvPoly n (rawToMvPoly n p)` equals
`encRawPoly p` identically. -/
theorem encMvPoly_rawToMvPoly {n : ℕ} {p : RawPoly} (hp : RawPoly.WF n p) :
    encMvPoly n (rawToMvPoly n p) = encRawPoly p :=
  congrArg encRawPoly (mvPolyToRaw_rawToMvPoly hp)

/-- Canonical injective binary encoding of finite polynomial bases
`Finset (MvPolynomial (Fin n) ℚ)`. -/
@[expose]
noncomputable def encPolyBasis (n : ℕ) : Finset (MvPolynomial (Fin n) ℚ) ↪ List Bool :=
  encFinset (encMvPoly n)

/-- Canonicalize a list of `RawPoly` into its deduplicated `bitsLt`-sorted representation. -/
@[expose]
def canonRawBasis (gs : List RawPoly) : List RawPoly :=
  canonSortByEnc encRawPoly gs

/-- Membership in `canonRawBasis gs` coincides with membership in `gs`. -/
theorem mem_canonRawBasis_iff {gs : List RawPoly} {g : RawPoly} :
    g ∈ canonRawBasis gs ↔ g ∈ gs :=
  (canonSortByEnc_spec encRawPoly gs).2 g

/-- Polynomial-time computability of `canonRawBasis`. -/
theorem polytime_canonBasis :
    ComputableInPolyTime canonRawBasis (encList encRawPoly) (encList encRawPoly) :=
  polytime_canonSortByEnc encRawPoly

/-- Alias for `polytime_canonBasis`. -/
theorem polytime_canonRawBasis :
    ComputableInPolyTime canonRawBasis (encList encRawPoly) (encList encRawPoly) :=
  polytime_canonBasis

/-- Canonicalizing a list of raw polynomials preserves the resulting `Finset` of polynomials. -/
theorem canonRawBasis_toFinset_eq {n : ℕ} {gs : List RawPoly}
    (_hgs : ∀ g ∈ gs, RawPoly.WF n g := by intro _ _; trivial) :
    ((canonRawBasis gs).map (rawToMvPoly n)).toFinset = (gs.map (rawToMvPoly n)).toFinset := by
  ext f
  simp only [List.mem_toFinset, List.mem_map, canonRawBasis,
    (canonSortByEnc_spec encRawPoly gs).2]

/-- If every `g ∈ gs` satisfies `RawPoly.WF n g`, then `encPolyBasis n` of the resulting `Finset`
equals `encList encRawPoly (canonRawBasis gs)` identically. -/
theorem encPolyBasis_of_wf {n : ℕ} {gs : List RawPoly} (hgs : ∀ g ∈ gs, RawPoly.WF n g) :
    encPolyBasis n ((gs.map (rawToMvPoly n)).toFinset) =
      encList encRawPoly (canonRawBasis gs) := by
  classical
  let S : Finset (MvPolynomial (Fin n) ℚ) := (gs.map (rawToMvPoly n)).toFinset
  change encList (encMvPoly n) (finsetToCanonList (encMvPoly n) S) =
    encList encRawPoly (canonSortByEnc encRawPoly gs)
  have h1 := finsetToCanonList_spec (encMvPoly n) S
  have h2 := canonSortByEnc_spec encRawPoly gs
  have hmap_eq : (finsetToCanonList (encMvPoly n) S).map mvPolyToRaw =
      canonSortByEnc encRawPoly gs := by
    refine eq_of_pairwise_bitsLt encRawPoly ?_ h2.1 fun p ↦ ?_
    · rw [List.pairwise_map]
      exact h1.1.imp id
    · rw [List.mem_map, h2.2]
      constructor
      · rintro ⟨f, hfS, rfl⟩
        have hfmem : f ∈ S := (h1.2 f).1 hfS
        obtain ⟨g, hgg, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hfmem)
        rwa [mvPolyToRaw_rawToMvPoly (hgs g hgg)]
      · intro hpg
        refine ⟨rawToMvPoly n p, (h1.2 _).2 (List.mem_toFinset.2 (List.mem_map_of_mem hpg)),
          mvPolyToRaw_rawToMvPoly (hgs p hpg)⟩
  rw [← hmap_eq]
  induction finsetToCanonList (encMvPoly n) S with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, encList_cons, ih]
    rfl

/-- Canonical injective binary encoding of a dependent polynomial basis
`Σ n, Finset (MvPolynomial (Fin n) ℚ)` (pairing `n` in unary with `encPolyBasis n`). -/
@[expose]
noncomputable def encBasisOut : (Σ n : ℕ, Finset (MvPolynomial (Fin n) ℚ)) ↪ List Bool :=
  encSigma encUnary encPolyBasis

/-- `encSigma` representation of `encBasisOut`. -/
theorem encBasisOut_apply (x : Σ n : ℕ, Finset (MvPolynomial (Fin n) ℚ)) :
    encBasisOut x = encSigma encUnary encPolyBasis x := rfl

/-- Canonical injective binary encoding of a membership certificate
`List (MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ)`. -/
@[expose]
noncomputable def encMembershipCert (n : ℕ) :
    List (MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ) ↪ List Bool :=
  encList (encPair (encMvPoly n) (encMvPoly n))

/-- Raw certificate type `List (RawPoly × RawPoly)`. -/
abbrev RawCert : Type := List (RawPoly × RawPoly)

/-- Binary encoding of `RawCert`. -/
abbrev encRawCert : RawCert ↪ List Bool := encList (encPair encRawPoly encRawPoly)

/-- Interpret a `RawCert` as a membership certificate over `MvPolynomial (Fin n) ℚ`. -/
@[expose]
noncomputable def rawToCert (n : ℕ) (cert : RawCert) :
    List (MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ) :=
  cert.map fun p ↦ (rawToMvPoly n p.1, rawToMvPoly n p.2)

/-- `rawToCert` on `[]` is `[]`. -/
theorem rawToCert_nil (n : ℕ) : rawToCert n [] = [] := rfl

/-- Map characterization of `rawToCert`. -/
theorem rawToCert_eq_map (n : ℕ) (cert : RawCert) :
    rawToCert n cert = cert.map (fun p ↦ (rawToMvPoly n p.1, rawToMvPoly n p.2)) := rfl

/-- When all cofactor and generator polynomials in `cert` satisfy `RawPoly.WF n`,
`encMembershipCert n (rawToCert n cert)` equals `encRawCert cert` identically. -/
theorem encMembershipCert_rawToCert {n : ℕ} {cert : RawCert}
    (hcert : ∀ p ∈ cert, RawPoly.WF n p.1 ∧ RawPoly.WF n p.2) :
    encMembershipCert n (rawToCert n cert) = encRawCert cert := by
  induction cert with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨h1, h2⟩ := hcert p List.mem_cons_self
    simp only [rawToCert, List.map_cons, encMembershipCert, encRawCert, encList_cons,
      encPair_apply, encMvPoly_rawToMvPoly h1, encMvPoly_rawToMvPoly h2]
    congr 1
    exact ih fun q hq ↦ hcert q (List.mem_cons_of_mem p hq)

/-- Canonical injective binary encoding of optional dependent membership certificates
`Σ n, Option (List (MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ))`. -/
@[expose]
noncomputable def encCertOut :
    (Σ n : ℕ, Option (List (MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ))) ↪ List Bool :=
  encSigma encUnary (fun n ↦ encOption (encMembershipCert n))

/-- `encSigma` representation of `encCertOut`. -/
theorem encCertOut_apply
    (x : Σ n : ℕ, Option (List (MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ))) :
    encCertOut x = encSigma encUnary (fun n ↦ encOption (encMembershipCert n)) x := rfl

/-- Raw representation `(relIdx, scopeIndices)` of a single CSP constraint. -/
abbrev RawConstraint : Type := ℕ × List ℕ

/-- Binary encoding of `RawConstraint`. -/
abbrev encRawConstraint : RawConstraint ↪ List Bool := encPair encUnary (encList encUnary)

/-- Raw representation `(numVars, constraints)` of a `CSP(Γ)` instance. -/
abbrev RawInstance : Type := ℕ × List RawConstraint

/-- Binary encoding of `RawInstance`. -/
abbrev encRawInstance : RawInstance ↪ List Bool := encPair encUnary (encList encRawConstraint)

/-- Fixed canonical enumeration of relations in a constraint language `Γ : Language D`. -/
@[expose]
noncomputable def langList {D : Finset ℚ} (Γ : Language D) : List (Relation D) :=
  Γ.toList

/-- Canonical index `< Γ.card` of a relation `R` in `langList Γ`. -/
@[expose]
noncomputable def relIndex {D : Finset ℚ} (Γ : Language D) (R : Relation D) : ℕ :=
  (langList Γ).idxOf R

/-- Convert a constraint `c : Constraint Γ n` into a `RawConstraint`. -/
@[expose]
noncomputable def constraintToRaw {D : Finset ℚ} (Γ : Language D) {n : ℕ}
    (c : Constraint Γ n) : RawConstraint :=
  (relIndex Γ c.rel, (List.finRange c.rel.arity).map fun j ↦ (c.scope j).val)

/-- Pair representation of `constraintToRaw Γ c`. -/
theorem constraintToRaw_eq_pair {D : Finset ℚ} (Γ : Language D) {n : ℕ} (c : Constraint Γ n) :
    constraintToRaw Γ c =
      (relIndex Γ c.rel, (List.finRange c.rel.arity).map fun j ↦ (c.scope j).val) := rfl

/-- `constraintToRaw Γ` is injective. -/
theorem constraintToRaw_injective {D : Finset ℚ} (Γ : Language D) (n : ℕ) :
    Function.Injective (constraintToRaw Γ (n := n)) := by
  rintro ⟨r₁, hr₁, s₁⟩ ⟨r₂, hr₂, s₂⟩ h
  simp only [constraintToRaw, Prod.mk.injEq] at h
  have hr₁_mem : r₁ ∈ langList Γ := Finset.mem_toList.2 hr₁
  have hr₂_mem : r₂ ∈ langList Γ := Finset.mem_toList.2 hr₂
  have hrel : r₁ = r₂ := by
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hr₁_mem)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hr₂_mem)
    have hidx : (langList Γ).idxOf r₁ = (langList Γ).idxOf r₂ := h.1
    rw [← h1, ← h2]
    simp [hidx]
  subst hrel
  congr
  funext j
  have hj := congrArg (fun l : List ℕ ↦ l.getD j.val 0) h.2
  exact Fin.ext (by simpa [List.getD_eq_getElem?_getD, j.2] using hj)

/-- Canonical binary encoding of `Constraint Γ n`. -/
@[expose]
noncomputable def encConstraint {D : Finset ℚ} (Γ : Language D) (n : ℕ) :
    Constraint Γ n ↪ List Bool where
  toFun c := encRawConstraint (constraintToRaw Γ c)
  inj' _ _ h := constraintToRaw_injective Γ n (encRawConstraint.injective h)

/-- Convert an `Instance Γ` into its canonical `RawInstance`. -/
@[expose]
noncomputable def instanceToRaw {D : Finset ℚ} (Γ : Language D) (C : Instance Γ) : RawInstance :=
  (C.numVars, (finsetToCanonList (encConstraint Γ C.numVars) C.constraints).map
    (constraintToRaw Γ))

/-- Canonical injective binary encoding of `Instance Γ`. -/
@[expose]
noncomputable def encInstance {D : Finset ℚ} (Γ : Language D) : Instance Γ ↪ List Bool where
  toFun C := encRawInstance (instanceToRaw Γ C)
  inj' := by
    rintro ⟨n₁, cs₁⟩ ⟨n₂, cs₂⟩ h
    have hraw := encRawInstance.injective h
    simp only [instanceToRaw, Prod.mk.injEq] at hraw
    obtain ⟨rfl, hmap⟩ := hraw
    have hlist := List.map_injective_iff.2 (constraintToRaw_injective Γ n₁) hmap
    exact congrArg (Instance.mk n₁) (finsetToCanonList_injective (encConstraint Γ n₁) hlist)

/-- Viewing `Instance Γ` as its canonical `RawInstance` is computable in polynomial time (zero-cost
identity on encoded words). -/
theorem polytime_instanceToRaw {D : Finset ℚ} (Γ : Language D) :
    ComputableInPolyTime (instanceToRaw Γ) (encInstance Γ) encRawInstance :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Membership characterization for `(instanceToRaw Γ C).2`. -/
theorem mem_instanceToRaw_constraints {D : Finset ℚ} (Γ : Language D) (C : Instance Γ)
    (rc : RawConstraint) :
    rc ∈ (instanceToRaw Γ C).2 ↔ ∃ c ∈ C.constraints, constraintToRaw Γ c = rc := by
  simp only [instanceToRaw, List.mem_map, (finsetToCanonList_spec _ C.constraints).2]

/-- The encoded length of `C : Instance Γ` is at least `C.numVars` and bounded above by a fixed
polynomial `A * (C.numVars + 1) ^ B` depending only on the fixed language `Γ`. -/
theorem length_encInstance_poly_numVars {D : Finset ℚ} (Γ : Language D) :
    (∀ C : Instance Γ, C.numVars ≤ (encInstance Γ C).length) ∧
      ∃ A B : ℕ, ∀ C : Instance Γ, (encInstance Γ C).length ≤ A * (C.numVars + 1) ^ B := by
  refine ⟨fun C ↦ ?_, ?_⟩
  · have h := length_le_encPair_left encUnary (encList encRawConstraint) (instanceToRaw Γ C)
    simpa [encInstance, encRawInstance, instanceToRaw] using h
  · let kMax : ℕ := Γ.sup Relation.arity
    let gCard : ℕ := Γ.card
    refine ⟨4 * gCard * (2 * gCard + 4 * kMax + 8) + 8, kMax + 1, fun C ↦ ?_⟩
    set n := C.numVars
    have hcard_cs : C.constraints.card ≤ gCard * (n + 1) ^ kMax := by
      calc C.constraints.card
          ≤ Fintype.card (Constraint Γ n) := Finset.card_le_univ _
        _ = Fintype.card (Σ R : {R // R ∈ Γ}, (Fin R.1.arity → Fin n)) :=
            Fintype.card_congr (Constraint.equivSigma Γ n)
        _ = ∑ R : {R // R ∈ Γ}, n ^ R.1.arity := by simp
        _ ≤ ∑ _R : {R // R ∈ Γ}, (n + 1) ^ kMax := Finset.sum_le_sum fun R _ ↦
            (Nat.pow_le_pow_left (Nat.le_succ n) _).trans
              (Nat.pow_le_pow_right (Nat.succ_pos n) (Finset.le_sup R.2))
        _ = gCard * (n + 1) ^ kMax := by simp [gCard]
    have hrc_bound : ∀ rc ∈ (instanceToRaw Γ C).2,
        (encRawConstraint rc).length ≤ (2 * gCard + 4 * kMax + 4) * (n + 1) := by
      intro rc hrc
      obtain ⟨c, _, rfl⟩ := (mem_instanceToRaw_constraints Γ C rc).1 hrc
      have hidx : relIndex Γ c.rel ≤ gCard := by
        refine (List.idxOf_lt_length_of_mem (Finset.mem_toList.2 c.rel_mem)).le.trans ?_
        simp [gCard]
      have har : c.rel.arity ≤ kMax := Finset.le_sup c.rel_mem
      have hscope :
          (encList encUnary ((List.finRange c.rel.arity).map fun j ↦ (c.scope j).val)).length ≤
            kMax * (2 * n + 1) := by
        refine (length_encList_le encUnary _ fun v hv ↦ ?_).trans
          (Nat.mul_le_mul_right _ (by simpa using har))
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hv
        simp only [encUnary_apply, List.length_replicate]
        exact (c.scope j).2.le
      rw [encRawConstraint, length_encPair]
      simp only [constraintToRaw, encUnary_apply, List.length_replicate]
      nlinarith
    have hlist_len : ((instanceToRaw Γ C).2).length ≤ gCard * (n + 1) ^ kMax := by
      simpa [instanceToRaw, length_finsetToCanonList] using hcard_cs
    have hlist_enc :
        (encList encRawConstraint (instanceToRaw Γ C).2).length ≤
          (gCard * (n + 1) ^ kMax) * (2 * ((2 * gCard + 4 * kMax + 4) * (n + 1)) + 1) :=
      (length_encList_le encRawConstraint (instanceToRaw Γ C).2 hrc_bound).trans
        (Nat.mul_le_mul_right _ hlist_len)
    have h1 : 1 ≤ (n + 1) ^ kMax := Nat.one_le_pow kMax (n + 1) (Nat.succ_pos n)
    have hmul1 : n + 1 ≤ (n + 1) ^ kMax * (n + 1) := by
      simpa using Nat.mul_le_mul_right (n + 1) h1
    have hsub : 2 * ((2 * gCard + 4 * kMax + 4) * (n + 1)) + 1 ≤
        2 * (2 * gCard + 4 * kMax + 8) * (n + 1) := by nlinarith
    have hlist_enc2 : (encList encRawConstraint (instanceToRaw Γ C).2).length ≤
        (2 * gCard * (2 * gCard + 4 * kMax + 8)) * ((n + 1) ^ kMax * (n + 1)) := by
      refine hlist_enc.trans ((Nat.mul_le_mul_left _ hsub).trans ?_)
      linarith
    change (encRawInstance (instanceToRaw Γ C)).length ≤ _
    rw [encRawInstance, length_encPair, pow_succ]
    have hfst : (encUnary (instanceToRaw Γ C).1).length = n := by
      simp [instanceToRaw, n]
    rw [hfst]
    linarith

/-- Canonical injective binary encoding of `IMPInput Γ`. -/
@[expose]
noncomputable def encIMPInput {D : Finset ℚ} (Γ : Language D) : IMPInput Γ ↪ List Bool where
  toFun inp := encPair (encInstance Γ) encRawPoly (inp.inst, mvPolyToRaw inp.poly)
  inj' := by
    rintro ⟨C₁, f₁⟩ ⟨C₂, f₂⟩ h
    have hp := (encPair (encInstance Γ) encRawPoly).injective h
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, hraw⟩ := hp
    have hf : f₁ = f₂ := (encMvPoly C₁.numVars).injective (congrArg encRawPoly hraw)
    subst hf
    rfl

/-- Canonical injective binary encoding of `IMPdInput Γ d`. -/
@[expose]
noncomputable def encIMPdInput {D : Finset ℚ} (Γ : Language D) (d : ℕ) :
    IMPdInput Γ d ↪ List Bool where
  toFun inp := encPair (encInstance Γ) encRawPoly (inp.inst, mvPolyToRaw inp.poly)
  inj' := by
    rintro ⟨C₁, f₁, _⟩ ⟨C₂, f₂, _⟩ h
    have hp := (encPair (encInstance Γ) encRawPoly).injective h
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, hraw⟩ := hp
    have hf : f₁ = f₂ := (encMvPoly C₁.numVars).injective (congrArg encRawPoly hraw)
    subst hf
    rfl

/-- Viewing `IMPdInput Γ d` as `(RawInstance, RawPoly)` is computable in polynomial time. -/
theorem polytime_impdToRaw {D : Finset ℚ} (Γ : Language D) (d : ℕ) :
    ComputableInPolyTime
      (fun inp : IMPdInput Γ d ↦ (instanceToRaw Γ inp.inst, mvPolyToRaw inp.poly))
      (encIMPdInput Γ d) (encPair encRawInstance encRawPoly) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Viewing `IMPInput Γ` as `(RawInstance, RawPoly)` is computable in polynomial time. -/
theorem polytime_impToRaw {D : Finset ℚ} (Γ : Language D) :
    ComputableInPolyTime
      (fun inp : IMPInput Γ ↦ (instanceToRaw Γ inp.inst, mvPolyToRaw inp.poly))
      (encIMPInput Γ) (encPair encRawInstance encRawPoly) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Converting a certified polynomial-time membership-proof finder for `IMPd Γ d` into membership
`IMPd Γ d ∈ Cslib.Complexity.P (encIMPdInput Γ d)`. -/
theorem impd_mem_P_of_cert_finder {D : Finset ℚ} {Γ : Language D} {d : ℕ}
    {prove : (inp : IMPdInput Γ d) →
      Option (List (MvPolynomial (Fin inp.inst.numVars) ℚ ×
                    MvPolynomial (Fin inp.inst.numVars) ℚ))}
    (hpoly : ComputableInPolyTime
      (fun inp ↦ (⟨inp.inst.numVars, prove inp⟩ :
        Σ n, Option (List (MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ))))
      (encIMPdInput Γ d) encCertOut)
    (hspec : ∀ inp : IMPdInput Γ d,
      (inp ∈ IMPd Γ d → ∃ cert, prove inp = some cert ∧
        IsMembershipProof inp.inst inp.poly cert) ∧
      (inp ∉ IMPd Γ d → prove inp = none)) :
    IMPd Γ d ∈ Cslib.Complexity.P (encIMPdInput Γ d) := by
  have hview : ComputableInPolyTime
      (fun x : Σ n, Option (List (MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ)) ↦
        (x.1, Option.map (encMembershipCert x.1) x.2))
      encCertOut (encPair encUnary (encOption encBits)) :=
    ComputableInPolyTime.sigmaView encUnary (encOption encBits)
      (fun n (o : Option (List (MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ))) ↦
        Option.map (encMembershipCert n) o)
      (fun _ o ↦ by cases o <;> rfl)
  have hdec : ComputableInPolyTime (fun inp : IMPdInput Γ d ↦ (prove inp).isSome)
      (encIMPdInput Γ d) encBool :=
    (ComputableInPolyTime.optionIsSome (hview.comp hpoly).snd').of_enc_eq fun inp ↦ by
      dsimp only [Function.comp_apply]
      cases prove inp <;> rfl
  refine ⟨fun inp ↦ (prove inp).isSome, hdec, fun inp ↦ ?_⟩
  dsimp only
  constructor
  · intro hmem
    obtain ⟨cert, hpr, _⟩ := (hspec inp).1 hmem
    simp [hpr]
  · intro hsome
    by_contra hnot
    rw [(hspec inp).2 hnot] at hsome
    simp at hsome

end CanonicalEncodings

end Papers.arxiv_2410_22102
