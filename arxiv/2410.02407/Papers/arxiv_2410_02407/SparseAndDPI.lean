module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frederik Uy, Dorian A. Gangloff,
   "Qudit-based quantum error-correcting codes from irreducible representations of SU(d)",
   arXiv:2410.02407 (v1), https://arxiv.org/abs/2410.02407. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02407.SupportToolkit

/-!
# Sparse and Doubly Permutation-Invariant Qudit Codes

Formalization of Sections IV.A–IV.B of Uy and Gangloff (`arXiv:2410.02407v1`) and Sections IV–V
of the Supplemental Material under standard Lean axioms:
- `symUnitVec` basis expansions (`eq_sum_symUnitVec_repr`, `codeWord_eq_sum_symUnitVec`),
  `l1Dist` parity, and Lemma S3 double-flip support and distance characterizations.
- Code weight measure `codeWeight` and expectation identities (`inner_codeWord_opD`,
  `inner_opD_opD_codeWord`, `inner_flipOp_flipOp_codeWord_of_sparse`).
- Theorem 6 (`sparse_condC1_condC2_ne_condC5`): sparse qudit codes satisfy `(C1)`, `(C2)` for
  distinct error pairs `(p, q) ≠ (r, s)`, and `(C5)`.
- Doubly permutation-invariant (DPI) equivalence (`mem_dsymSpace_iff`,
  `isDPI_iff_codeWord_zero_mem_dsymSpace`, `isDPI_iff_exists_coeff`).
- Theorem 7 (`dpi_condC3_condC4`): DPI qudit codes satisfying `(QF1)` and `(QF2)` satisfy `(C3)`
  and `(C4)` for `d ≥ 3`.

## Main declarations

- `eq_sum_symUnitVec_repr`, `codeWord_eq_sum_symUnitVec`, `even_l1Dist`,
  `l1Dist_eq_two_or_four_of_inner_flipOp_ne_zero`, `flipOp_symBasisVec_mem_span`,
  `stepDelta`, `doubleStepTargets`, `flipOp_flipOp_symBasisVec_mem_span_doubleStepTargets`,
  `mem_doubleStepTargets_disjoint_iff`, `mem_doubleStepTargets_eq_right_iff`,
  `mem_doubleStepTargets_eq_left_iff`, `literal_lemmaS3_case3_counterexample`,
  `flipOp_flipOp_symBasisVec_mem_span`.
- `codeWeight`, `codeWeight_nonneg`, `codeWeight_pos_iff`, `sum_codeWeight_eq_one`,
  `codeWord_inner_eq_zero_of_support`, `codeWord_inner_diag_sum`, `inner_codeWord_opD`,
  `inner_opD_opD_codeWord`, `inner_flipOp_flipOp_codeWord_of_sparse`.
- `sparse_condC1`, `sparse_condC2Pair_ne`, `sparse_condC5`, `sparse_condC1_condC2_ne_condC5`.
- `permRel_equivalence`, `mem_dsymSpace_iff`, `isDPI_iff_opZ_and_mem_dsymSpace`,
  `isDPI_iff_support_Uset_and_mem_dsymSpace`, `isDPI_iff_codeWord_zero_mem_dsymSpace`,
  `exists_dpi_codeWord_one_not_mem_dsymSpace`, `exists_Wset_orbit_reps`, `isDPI_iff_exists_coeff`.
- `dpi_moment1_eq`, `dpi_moment2_sq_eq`, `dpi_moment2_zero_mul_eq`, `dpi_moment2_mul_eq`,
  `dpi_qf1_moment_diff_eq_zero`, `dpi_condC3`, `dpi_condC4`, `dpi_condC3_condC4`.

## Source correspondence

- `ms.tex:352–375`, `supplement.tex:384–477`: Lemma S3 and Theorem 6
  (`flipOp_flipOp_symBasisVec_mem_span_doubleStepTargets`, `sparse_condC1_condC2_ne_condC5`).
- `ms.tex:384–411`: DPI characterizations (`mem_dsymSpace_iff`,
  `isDPI_iff_codeWord_zero_mem_dsymSpace`, `isDPI_iff_exists_coeff`).
- `ms.tex:414–422`, `supplement.tex:480–572`: Theorem 7 (`dpi_condC3_condC4`).

## Formalization Notes

- Lemma S3(iii) (`supplement.tex:411–421`, Eq. `(S72)`) swaps indices `p` and `q` in the `±2`
  coordinate; `literal_lemmaS3_case3_counterexample` refutes the literal coordinate list at
  `d = 3, N = 4` while `flipOp_flipOp_symBasisVec_mem_span_doubleStepTargets` and
  `mem_doubleStepTargets_eq_left_iff` prove the exact repaired 4-vector span.
- `ms.tex:402–411` (Eqs. `(36)`–`(37)`) states that `range C ⊆ DSym^N(ℂ^d)` is equivalent to
  `|0̄⟩ ∈ DSym^N(ℂ^d)`; `exists_dpi_codeWord_one_not_mem_dsymSpace` shows `opX` does not preserve
  `DSym^N(ℂ^d)` at `d = 3, N = 4`, so Eq. `(37)` characterizes `|0̄⟩ ∈ DSym^N(ℂ^d)`.
- In the proof of Theorem 7 (`supplement.tex:560–564`, Eq. `(S104)`), the `ℓ = d - 3` expectation
  in `(C4)` evaluates to the `k`-independent constant `M_{12} - M_{11}` (half the negation of the
  `ℓ = d - 2` constant `2 M_{11} - 2 M_{12}`) rather than `0`; Theorem 7 itself holds verbatim.
-/

public section

namespace Papers.arxiv_2410_02407

open scoped ComplexConjugate InnerProductSpace Matrix Papers.arxiv_2410_02407

/-! ### Section 1: Symmetric-unit-vector expansions, distance bounds, and code weight measure -/

/-- Distinct natural numbers strictly less than `d` have distinct images in `ZMod d`. -/
theorem zmod_cast_ne_of_ne_lt {d a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    (a : ZMod d) ≠ (b : ZMod d) := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  exact hab hv

/-- Expansion of any state `ψ ∈ Sym^N(ℂ^d)` in the orthonormal basis `{symUnitVec u}`. -/
theorem eq_sum_symUnitVec_repr {d N : ℕ} [NeZero d] (ψ : symSpace d N) :
    ψ = ∑ u : WeightVec d N,
      ((symBasis d N).repr ψ u * (Real.sqrt (Nat.multinomial Finset.univ u.1 : ℝ) : ℂ)) •
        symUnitVec u := by
  have hsum : ψ = ∑ u : WeightVec d N, (symBasis d N).repr ψ u • symBasisVec u := by
    simpa [symBasis_apply] using ((symBasis d N).sum_repr ψ).symm
  conv_lhs => rw [hsum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [symBasisVec_eq_smul_symUnitVec, smul_smul]

/-- Expansion of codeword `|k̄⟩` of a covariant code in terms of `|0̄⟩` coefficients. -/
theorem codeWord_eq_sum_symUnitVec {d N : ℕ} [NeZero d]
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (k : ZMod d) :
    C (logicalKet k) = ∑ u : WeightVec d N,
      ((symBasis d N).repr (C (logicalKet 0)) u *
        (Real.sqrt (Nat.multinomial Finset.univ u.1 : ℝ) : ℂ)) •
        symUnitVec (shiftWeight u k) := by
  rw [← opX_val_codeWord_zero hC k]
  conv_lhs => rw [eq_sum_symUnitVec_repr (C (logicalKet 0))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, opX_pow_symUnitVec, ZMod.natCast_zmod_val]

/-- The `ℓ¹` distance between any two weight vectors of the same total weight is even. -/
theorem even_l1Dist {d N : ℕ} [NeZero d] (u v : WeightVec d N) : Even (l1Dist u v) := by
  have hpar : ∀ x : ℤ, ∃ k : ℤ, (Int.natAbs x : ℤ) = x + 2 * k := fun x =>
    ⟨if 0 ≤ x then 0 else -x, by
      split_ifs with hx
      · simp [Int.natAbs_of_nonneg hx]
      · have := Int.ofNat_natAbs_of_nonpos (le_of_lt (not_le.mp hx)); omega⟩
  choose k hk using fun ξ : ZMod d => hpar ((u.1 ξ : ℤ) - (v.1 ξ : ℤ))
  have hzero : ∑ ξ : ZMod d, ((u.1 ξ : ℤ) - (v.1 ξ : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, u.2, v.2, sub_self]
  have hsumZ : (l1Dist u v : ℤ) = ((2 : ℕ) : ℤ) * ∑ ξ : ZMod d, k ξ := by
    rw [l1Dist_def, Nat.cast_sum]
    simp_rw [hk, Finset.sum_add_distrib, hzero, zero_add, ← Finset.mul_sum]
    norm_num
  obtain ⟨m, hm⟩ := Int.natCast_dvd_natCast.mp ⟨∑ ξ : ZMod d, k ξ, hsumZ⟩
  exact ⟨m, by omega⟩

/-- A nonzero single-flip matrix element `⟨u | flipOp Γ p q | v⟩` forces `l1Dist u v = 2`. -/
theorem l1Dist_eq_two_of_inner_symUnitVec_flipOp_ne_zero {d N : ℕ} [NeZero d] (Γ : FlipKind)
    {p q : ZMod d} (hpq : p ≠ q) {u v : WeightVec d N}
    (hne : ⟪symUnitVec u, flipOp Γ p q (symUnitVec v)⟫_ℂ ≠ 0) : l1Dist u v = 2 := by
  by_contra hdist
  exact hne (inner_symUnitVec_flipOp_eq_zero_of_ne Γ hpq hdist)

/-- A nonzero double-flip matrix element for distinct pairs `(p, q) ≠ (r, s)` forces
`l1Dist u v ∈ {2, 4}` (`supplement.tex:474`). -/
theorem l1Dist_eq_two_or_four_of_inner_flipOp_ne_zero {d N : ℕ} [NeZero d] (Γ Υ : FlipKind)
    {p q r s : ℕ} (hpq : p < q) (hq : q < d) (hrs : r < s) (hs : s < d)
    (hpair : (p, q) ≠ (r, s)) {u v : WeightVec d N}
    (hne : ⟪flipOp Γ (p : ZMod d) (q : ZMod d) (symUnitVec u),
      flipOp Υ (r : ZMod d) (s : ZMod d) (symUnitVec v)⟫_ℂ ≠ 0) :
    l1Dist u v = 2 ∨ l1Dist u v = 4 := by
  have hpqZ : (p : ZMod d) ≠ (q : ZMod d) :=
    zmod_cast_ne_of_ne_lt (lt_trans hpq hq) hq (ne_of_lt hpq)
  have hrsZ : (r : ZMod d) ≠ (s : ZMod d) :=
    zmod_cast_ne_of_ne_lt (lt_trans hrs hs) hs (ne_of_lt hrs)
  have hle : l1Dist u v ≤ 4 := by
    by_contra hlt
    exact hne (inner_flipOp_flipOp_symUnitVec_eq_zero_of_lt Γ Υ hpqZ hrsZ (Nat.lt_of_not_ge hlt))
  have huv : u ≠ v := by
    rintro rfl
    exact hne (inner_flipOp_flipOp_symUnitVec_ne_pair Γ Υ hpq hq hrs hs hpair u)
  have hpos : 0 < l1Dist u v :=
    Nat.pos_of_ne_zero fun hz => huv ((l1Dist_eq_zero_iff u v).mp hz)
  obtain ⟨m, hm⟩ := even_l1Dist u v
  omega

/-- Single-flip span bound (`supplement.tex:199`): `flipOp Γ p q |S_u⟩` lies in the span of
basis vectors at `ℓ¹` distance `2` from `u`. -/
theorem flipOp_symBasisVec_mem_span {d N : ℕ} [NeZero d] (Γ : FlipKind) {p q : ZMod d}
    (hpq : p ≠ q) (u : WeightVec d N) :
    flipOp Γ p q (symBasisVec u) ∈
      Submodule.span ℂ (symBasisVec '' {v : WeightVec d N | l1Dist u v = 2}) := by
  have hmem : ∀ {a b : ZMod d} (hab : a ≠ b) (hb : 0 < u.1 b) (c : ℂ),
      c • symBasisVec (stepWeight u a b hab hb) ∈
        Submodule.span ℂ (symBasisVec '' {v : WeightVec d N | l1Dist u v = 2}) :=
    fun {a b} hab hb c => Submodule.smul_mem _ c (Submodule.subset_span
      ⟨stepWeight u a b hab hb, l1Dist_stepWeight u hab hb, rfl⟩)
  cases Γ with
  | sym =>
    rw [flipOp_sym, opS_symBasisVec hpq]
    refine Submodule.add_mem _ ?_ ?_
    · split_ifs with hq
      · exact hmem hpq hq _
      · exact Submodule.zero_mem _
    · split_ifs with hp
      · exact hmem hpq.symm hp _
      · exact Submodule.zero_mem _
  | antisym =>
    rw [flipOp_antisym, opA_symBasisVec hpq]
    refine Submodule.add_mem _ ?_ ?_
    · split_ifs with hq
      · exact hmem hpq hq _
      · exact Submodule.zero_mem _
    · split_ifs with hp
      · exact hmem hpq.symm hp _
      · exact Submodule.zero_mem _

/-- Signed unit coordinate shift `e_a - e_b` in `ZMod d → ℤ`. -/
def stepDelta {d : ℕ} (a b ξ : ZMod d) : ℤ :=
  (if ξ = a then 1 else 0) - (if ξ = b then 1 else 0)

/-- The (at most 4-element) set of weight vectors reachable from `u` by one `±(e_r - e_s)` step
followed by one `±(e_p - e_q)` step (Lemma S3, `supplement.tex:384–423`). -/
def doubleStepTargets {d N : ℕ} [NeZero d] (u : WeightVec d N) (p q r s : ZMod d) :
    Set (WeightVec d N) :=
  {v : WeightVec d N |
    (∀ ξ, (v.1 ξ : ℤ) = (u.1 ξ : ℤ) + stepDelta p q ξ + stepDelta r s ξ) ∨
    (∀ ξ, (v.1 ξ : ℤ) = (u.1 ξ : ℤ) + stepDelta q p ξ + stepDelta r s ξ) ∨
    (∀ ξ, (v.1 ξ : ℤ) = (u.1 ξ : ℤ) + stepDelta p q ξ + stepDelta s r ξ) ∨
    (∀ ξ, (v.1 ξ : ℤ) = (u.1 ξ : ℤ) + stepDelta q p ξ + stepDelta s r ξ)}

private theorem stepWeight_int_eq {d N : ℕ} [NeZero d] (u : WeightVec d N) {a b : ZMod d}
    (hab : a ≠ b) (hb : 0 < u.1 b) (ξ : ZMod d) :
    ((stepWeight u a b hab hb).1 ξ : ℤ) = (u.1 ξ : ℤ) + stepDelta a b ξ := by
  simp only [stepWeight_apply, stepDelta]
  by_cases h1 : ξ = a
  · subst h1; simp [hab]
  · by_cases h2 : ξ = b
    · subst h2; simp only [h1, ↓reduceIte]; omega
    · simp [h1, h2]

private theorem flipOp_symBasisVec_mem_span_of_steps {d N : ℕ} [NeZero d] (Γ : FlipKind)
    {p q : ZMod d} (hpq : p ≠ q) (w : WeightVec d N) {S : Set (WeightVec d N)}
    (h1 : ∀ hq : 0 < w.1 q, stepWeight w p q hpq hq ∈ S)
    (h2 : ∀ hp : 0 < w.1 p, stepWeight w q p hpq.symm hp ∈ S) :
    flipOp Γ p q (symBasisVec w) ∈ Submodule.span ℂ (symBasisVec '' S) := by
  have hi : ∀ (v : WeightVec d N) (c : ℂ), v ∈ S →
      c • symBasisVec v ∈ Submodule.span ℂ (symBasisVec '' S) := fun v c hv =>
    Submodule.smul_mem _ c (Submodule.subset_span ⟨v, hv, rfl⟩)
  cases Γ with
  | sym =>
    rw [flipOp_sym, opS_symBasisVec hpq]
    refine Submodule.add_mem _ ?_ ?_
    · split_ifs with hq; exacts [hi _ _ (h1 hq), Submodule.zero_mem _]
    · split_ifs with hp; exacts [hi _ _ (h2 hp), Submodule.zero_mem _]
  | antisym =>
    rw [flipOp_antisym, opA_symBasisVec hpq]
    refine Submodule.add_mem _ ?_ ?_
    · split_ifs with hq; exacts [hi _ _ (h1 hq), Submodule.zero_mem _]
    · split_ifs with hp; exacts [hi _ _ (h2 hp), Submodule.zero_mem _]

/-- Explicit Lemma S3 (`supplement.tex:384–427`): for any `p ≠ q`, `r ≠ s`, and weight vector `u`,
`flipOp Γ p q (flipOp Υ r s |S_u⟩)` lies in the span of the at most four shifted symmetric basis
vectors in `doubleStepTargets u p q r s`. Covers disjoint pairs (i), shared right index `q = s`
(ii), repaired shared left index `p = r` (iii), and crossing pairs `q = r` / `p = s`. -/
theorem flipOp_flipOp_symBasisVec_mem_span_doubleStepTargets {d N : ℕ} [NeZero d]
    (Γ Υ : FlipKind) {p q r s : ZMod d} (hpq : p ≠ q) (hrs : r ≠ s) (u : WeightVec d N) :
    flipOp Γ p q (flipOp Υ r s (symBasisVec u)) ∈
      Submodule.span ℂ (symBasisVec '' doubleStepTargets u p q r s) := by
  have hstep : ∀ {a b : ZMod d} (hab : a ≠ b) (hb : 0 < u.1 b) (c : ℂ)
      (hL : ∀ v : WeightVec d N,
        (∀ ξ, (v.1 ξ : ℤ) = (u.1 ξ : ℤ) + stepDelta p q ξ + stepDelta a b ξ) →
          v ∈ doubleStepTargets u p q r s)
      (hR : ∀ v : WeightVec d N,
        (∀ ξ, (v.1 ξ : ℤ) = (u.1 ξ : ℤ) + stepDelta q p ξ + stepDelta a b ξ) →
          v ∈ doubleStepTargets u p q r s),
      flipOp Γ p q (c • symBasisVec (stepWeight u a b hab hb)) ∈
        Submodule.span ℂ (symBasisVec '' doubleStepTargets u p q r s) :=
    fun {a b} hab hb c hL hR => by
      rw [map_smul]
      refine Submodule.smul_mem _ c (flipOp_symBasisVec_mem_span_of_steps Γ hpq _ ?_ ?_)
      · intro hq; exact hL _ fun ξ => by
          rw [stepWeight_int_eq _ hpq hq ξ, stepWeight_int_eq u hab hb ξ]; ring
      · intro hp; exact hR _ fun ξ => by
          rw [stepWeight_int_eq _ hpq.symm hp ξ, stepWeight_int_eq u hab hb ξ]; ring
  have h1 : ∀ hs : 0 < u.1 s, ∀ c : ℂ,
      flipOp Γ p q (c • symBasisVec (stepWeight u r s hrs hs)) ∈
        Submodule.span ℂ (symBasisVec '' doubleStepTargets u p q r s) := fun hs c =>
    hstep hrs hs c (fun _ h => Or.inl h) (fun _ h => Or.inr (Or.inl h))
  have h2 : ∀ hr : 0 < u.1 r, ∀ c : ℂ,
      flipOp Γ p q (c • symBasisVec (stepWeight u s r hrs.symm hr)) ∈
        Submodule.span ℂ (symBasisVec '' doubleStepTargets u p q r s) := fun hr c =>
    hstep hrs.symm hr c (fun _ h => Or.inr (Or.inr (Or.inl h)))
      (fun _ h => Or.inr (Or.inr (Or.inr h)))
  cases Υ with
  | sym =>
    rw [flipOp_sym, opS_symBasisVec hrs, map_add]
    refine Submodule.add_mem _ ?_ ?_
    · split_ifs with hs; exacts [h1 hs _, by rw [map_zero]; exact Submodule.zero_mem _]
    · split_ifs with hr; exacts [h2 hr _, by rw [map_zero]; exact Submodule.zero_mem _]
  | antisym =>
    rw [flipOp_antisym, opA_symBasisVec hrs, map_add]
    refine Submodule.add_mem _ ?_ ?_
    · split_ifs with hs; exacts [h1 hs _, by rw [map_zero]; exact Submodule.zero_mem _]
    · split_ifs with hr; exacts [h2 hr _, by rw [map_zero]; exact Submodule.zero_mem _]

private theorem stepDelta_disjoint_iff {d N : ℕ} [NeZero d] {u v : WeightVec d N}
    {a b c e : ZMod d} (hab : a ≠ b) (hce : c ≠ e) (hac : a ≠ c) (hae : a ≠ e)
    (hbc : b ≠ c) (hbe : b ≠ e) :
    (∀ ξ, (v.1 ξ : ℤ) = (u.1 ξ : ℤ) + stepDelta a b ξ + stepDelta c e ξ) ↔
      ((v.1 a : ℤ) = u.1 a + 1 ∧ (v.1 b : ℤ) = u.1 b - 1 ∧
       (v.1 c : ℤ) = u.1 c + 1 ∧ (v.1 e : ℤ) = u.1 e - 1) ∧
      (∀ i : ZMod d, i ≠ a → i ≠ b → i ≠ c → i ≠ e → v.1 i = u.1 i) := by
  constructor
  · intro hv
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun i h1 h2 h3 h4 => ?_⟩
    · have := hv a; simp only [stepDelta, ↓reduceIte, hab, hac, hae] at this; omega
    · have := hv b; simp only [stepDelta, ↓reduceIte, hab.symm, hbc, hbe] at this; omega
    · have := hv c; simp only [stepDelta, ↓reduceIte, hac.symm, hbc.symm, hce] at this; omega
    · have := hv e; simp only [stepDelta, ↓reduceIte, hae.symm, hbe.symm, hce.symm] at this; omega
    · have := hv i; simp only [stepDelta, h1, h2, h3, h4, ↓reduceIte] at this; omega
  · rintro ⟨⟨ha, hb, hc, he⟩, hrest⟩ ξ
    by_cases h1 : ξ = a
    · subst h1; simp only [stepDelta, ↓reduceIte, hab, hac, hae]; omega
    · by_cases h2 : ξ = b
      · subst h2; simp only [stepDelta, ↓reduceIte, hab.symm, hbc, hbe]; omega
      · by_cases h3 : ξ = c
        · subst h3; simp only [stepDelta, ↓reduceIte, hac.symm, hbc.symm, hce]; omega
        · by_cases h4 : ξ = e
          · subst h4; simp only [stepDelta, ↓reduceIte, hae.symm, hbe.symm, hce.symm]; omega
          · simp only [stepDelta, h1, h2, h3, h4, ↓reduceIte, hrest ξ h1 h2 h3 h4]; ring

/-- Lemma S3(i) explicit coordinate characterization (`supplement.tex:387–397`) for pairwise
distinct indices `{p, q} ∩ {r, s} = ∅`. -/
theorem mem_doubleStepTargets_disjoint_iff {d N : ℕ} [NeZero d] {u v : WeightVec d N}
    {p q r s : ZMod d} (hpq : p ≠ q) (hrs : r ≠ s) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) :
    v ∈ doubleStepTargets u p q r s ↔
      (((v.1 p : ℤ) = u.1 p + 1 ∧ (v.1 q : ℤ) = u.1 q - 1 ∧
        (v.1 r : ℤ) = u.1 r + 1 ∧ (v.1 s : ℤ) = u.1 s - 1) ∨
       ((v.1 p : ℤ) = u.1 p - 1 ∧ (v.1 q : ℤ) = u.1 q + 1 ∧
        (v.1 r : ℤ) = u.1 r + 1 ∧ (v.1 s : ℤ) = u.1 s - 1) ∨
       ((v.1 p : ℤ) = u.1 p + 1 ∧ (v.1 q : ℤ) = u.1 q - 1 ∧
        (v.1 r : ℤ) = u.1 r - 1 ∧ (v.1 s : ℤ) = u.1 s + 1) ∨
       ((v.1 p : ℤ) = u.1 p - 1 ∧ (v.1 q : ℤ) = u.1 q + 1 ∧
        (v.1 r : ℤ) = u.1 r - 1 ∧ (v.1 s : ℤ) = u.1 s + 1)) ∧
      (∀ i : ZMod d, i ≠ p → i ≠ q → i ≠ r → i ≠ s → v.1 i = u.1 i) := by
  simp only [doubleStepTargets, Set.mem_ofPred_eq,
    stepDelta_disjoint_iff hpq hrs hpr hps hqr hqs,
    stepDelta_disjoint_iff hpq.symm hrs hqr hqs hpr hps,
    stepDelta_disjoint_iff hpq hrs.symm hps hpr hqs hqr,
    stepDelta_disjoint_iff hpq.symm hrs.symm hqs hqr hps hpr]
  constructor
  · rintro (⟨h, hr⟩ | ⟨h, hr⟩ | ⟨h, hr⟩ | ⟨h, hr⟩)
    · exact ⟨Or.inl h, hr⟩
    · exact ⟨Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2.1, h.2.2.2⟩),
        fun i hp hq hrr hs => hr i hq hp hrr hs⟩
    · exact ⟨Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩)),
        fun i hp hq hrr hs => hr i hp hq hs hrr⟩
    · exact ⟨Or.inr (Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩)),
        fun i hp hq hrr hs => hr i hq hp hs hrr⟩
  · rintro ⟨(h | h | h | h), hr⟩
    · exact Or.inl ⟨h, hr⟩
    · exact Or.inr (Or.inl ⟨⟨h.2.1, h.1, h.2.2.1, h.2.2.2⟩,
        fun i hq hp hrr hs => hr i hp hq hrr hs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩,
        fun i hp hq hs hrr => hr i hp hq hrr hs⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩,
        fun i hq hp hs hrr => hr i hp hq hrr hs⟩))

private theorem stepDelta_shared_iff {d N : ℕ} [NeZero d] {u v : WeightVec d N}
    {p q r : ZMod d} (hpq : p ≠ q) (hrq : r ≠ q) (hpr : p ≠ r) (ε₁ ε₂ : ℤ) :
    (∀ ξ, (v.1 ξ : ℤ) = (u.1 ξ : ℤ) + ε₁ * stepDelta p q ξ + ε₂ * stepDelta r q ξ) ↔
      ((v.1 p : ℤ) = u.1 p + ε₁ ∧ (v.1 q : ℤ) = u.1 q - ε₁ - ε₂ ∧
       (v.1 r : ℤ) = u.1 r + ε₂) ∧
      (∀ i : ZMod d, i ≠ p → i ≠ q → i ≠ r → v.1 i = u.1 i) := by
  constructor
  · intro hv
    refine ⟨⟨?_, ?_, ?_⟩, fun i hip hiq hir => ?_⟩
    · have := hv p; simp only [stepDelta, ↓reduceIte, hpq, hpr] at this; omega
    · have := hv q; simp only [stepDelta, ↓reduceIte, hpq.symm, hrq.symm] at this; omega
    · have := hv r; simp only [stepDelta, ↓reduceIte, hpr.symm, hrq] at this; omega
    · have := hv i; simp only [stepDelta, hip, hiq, hir, ↓reduceIte] at this; omega
  · rintro ⟨⟨hp, hq, hr⟩, hrest⟩ ξ
    by_cases hxp : ξ = p
    · subst hxp; simp only [stepDelta, ↓reduceIte, hpq, hpr]; omega
    · by_cases hxq : ξ = q
      · subst hxq; simp only [stepDelta, ↓reduceIte, hpq.symm, hrq.symm]; omega
      · by_cases hxr : ξ = r
        · subst hxr; simp only [stepDelta, ↓reduceIte, hpr.symm, hrq]; omega
        · simp only [stepDelta, hxp, hxq, hxr, ↓reduceIte, hrest ξ hxp hxq hxr]; ring

/-- Lemma S3(ii) explicit coordinate characterization (`supplement.tex:399–409`) for `p ≠ r` and
shared second index `q = s`. -/
theorem mem_doubleStepTargets_eq_right_iff {d N : ℕ} [NeZero d] {u v : WeightVec d N}
    {p q r : ZMod d} (hpq : p ≠ q) (hrq : r ≠ q) (hpr : p ≠ r) :
    v ∈ doubleStepTargets u p q r q ↔
      (((v.1 p : ℤ) = u.1 p + 1 ∧ (v.1 q : ℤ) = u.1 q - 2 ∧ (v.1 r : ℤ) = u.1 r + 1) ∨
       ((v.1 p : ℤ) = u.1 p - 1 ∧ v.1 q = u.1 q ∧ (v.1 r : ℤ) = u.1 r + 1) ∨
       ((v.1 p : ℤ) = u.1 p + 1 ∧ v.1 q = u.1 q ∧ (v.1 r : ℤ) = u.1 r - 1) ∨
       ((v.1 p : ℤ) = u.1 p - 1 ∧ (v.1 q : ℤ) = u.1 q + 2 ∧ (v.1 r : ℤ) = u.1 r - 1)) ∧
      (∀ i : ZMod d, i ≠ p → i ≠ q → i ≠ r → v.1 i = u.1 i) := by
  have hs : ∀ a b ξ : ZMod d, stepDelta b a ξ = -stepDelta a b ξ := fun a b ξ => by
    simp only [stepDelta]; ring
  have h1 : (∀ ξ, (v.1 ξ : ℤ) = (u.1 ξ : ℤ) + stepDelta p q ξ + stepDelta r q ξ) ↔
      ((v.1 p : ℤ) = u.1 p + 1 ∧ (v.1 q : ℤ) = u.1 q - 2 ∧ (v.1 r : ℤ) = u.1 r + 1) ∧
      (∀ i, i ≠ p → i ≠ q → i ≠ r → v.1 i = u.1 i) := by
    have := stepDelta_shared_iff (u := u) (v := v) hpq hrq hpr 1 1
    simp only [one_mul] at this
    rw [this]; constructor <;> rintro ⟨⟨a, b, c⟩, hr⟩ <;> exact ⟨⟨a, by omega, c⟩, hr⟩
  have h2 : (∀ ξ, (v.1 ξ : ℤ) = (u.1 ξ : ℤ) + stepDelta q p ξ + stepDelta r q ξ) ↔
      ((v.1 p : ℤ) = u.1 p - 1 ∧ v.1 q = u.1 q ∧ (v.1 r : ℤ) = u.1 r + 1) ∧
      (∀ i, i ≠ p → i ≠ q → i ≠ r → v.1 i = u.1 i) := by
    have := stepDelta_shared_iff (u := u) (v := v) hpq hrq hpr (-1) 1
    simp only [neg_one_mul, one_mul, ← hs p q] at this
    rw [this]; constructor <;> rintro ⟨⟨a, b, c⟩, hr⟩ <;> exact ⟨⟨by omega, by omega, c⟩, hr⟩
  have h3 : (∀ ξ, (v.1 ξ : ℤ) = (u.1 ξ : ℤ) + stepDelta p q ξ + stepDelta q r ξ) ↔
      ((v.1 p : ℤ) = u.1 p + 1 ∧ v.1 q = u.1 q ∧ (v.1 r : ℤ) = u.1 r - 1) ∧
      (∀ i, i ≠ p → i ≠ q → i ≠ r → v.1 i = u.1 i) := by
    have := stepDelta_shared_iff (u := u) (v := v) hpq hrq hpr 1 (-1)
    simp only [one_mul, neg_one_mul, ← hs r q] at this
    rw [this]; constructor <;> rintro ⟨⟨a, b, c⟩, hr⟩ <;> exact ⟨⟨a, by omega, by omega⟩, hr⟩
  have h4 : (∀ ξ, (v.1 ξ : ℤ) = (u.1 ξ : ℤ) + stepDelta q p ξ + stepDelta q r ξ) ↔
      ((v.1 p : ℤ) = u.1 p - 1 ∧ (v.1 q : ℤ) = u.1 q + 2 ∧ (v.1 r : ℤ) = u.1 r - 1) ∧
      (∀ i, i ≠ p → i ≠ q → i ≠ r → v.1 i = u.1 i) := by
    have := stepDelta_shared_iff (u := u) (v := v) hpq hrq hpr (-1) (-1)
    simp only [neg_one_mul, ← hs p q, ← hs r q] at this
    rw [this]; constructor <;> rintro ⟨⟨a, b, c⟩, hr⟩ <;> exact ⟨⟨by omega, by omega, by omega⟩, hr⟩
  simp only [doubleStepTargets, Set.mem_ofPred_eq, h1, h2, h3, h4, ← or_and_right]

/-- Repaired Lemma S3(iii) explicit coordinate characterization (`supplement.tex:411–421`) for
shared first index `p = r` and `q ≠ s` (correcting the `p ↔ q` swap in `supplement.tex:417–420`). -/
theorem mem_doubleStepTargets_eq_left_iff {d N : ℕ} [NeZero d] {u v : WeightVec d N}
    {p q s : ZMod d} (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) :
    v ∈ doubleStepTargets u p q p s ↔
      (((v.1 p : ℤ) = u.1 p + 2 ∧ (v.1 q : ℤ) = u.1 q - 1 ∧ (v.1 s : ℤ) = u.1 s - 1) ∨
       (v.1 p = u.1 p ∧ (v.1 q : ℤ) = u.1 q + 1 ∧ (v.1 s : ℤ) = u.1 s - 1) ∨
       (v.1 p = u.1 p ∧ (v.1 q : ℤ) = u.1 q - 1 ∧ (v.1 s : ℤ) = u.1 s + 1) ∨
       ((v.1 p : ℤ) = u.1 p - 2 ∧ (v.1 q : ℤ) = u.1 q + 1 ∧ (v.1 s : ℤ) = u.1 s + 1)) ∧
      (∀ i : ZMod d, i ≠ p → i ≠ q → i ≠ s → v.1 i = u.1 i) := by
  have hswap : doubleStepTargets u p q p s = doubleStepTargets u q p s p := by
    ext w; simp only [doubleStepTargets, Set.mem_ofPred_eq]; tauto
  rw [hswap, mem_doubleStepTargets_eq_right_iff hpq.symm hps.symm hqs]
  constructor
  · rintro ⟨(⟨hq, hp, hs⟩ | ⟨hq, hp, hs⟩ | ⟨hq, hp, hs⟩ | ⟨hq, hp, hs⟩), hrest⟩
    · exact ⟨Or.inr (Or.inr (Or.inr ⟨hp, hq, hs⟩)), fun i hip hiq his => hrest i hiq hip his⟩
    · exact ⟨Or.inr (Or.inr (Or.inl ⟨hp, hq, hs⟩)), fun i hip hiq his => hrest i hiq hip his⟩
    · exact ⟨Or.inr (Or.inl ⟨hp, hq, hs⟩), fun i hip hiq his => hrest i hiq hip his⟩
    · exact ⟨Or.inl ⟨hp, hq, hs⟩, fun i hip hiq his => hrest i hiq hip his⟩
  · rintro ⟨(⟨hp, hq, hs⟩ | ⟨hp, hq, hs⟩ | ⟨hp, hq, hs⟩ | ⟨hp, hq, hs⟩), hrest⟩
    · exact ⟨Or.inr (Or.inr (Or.inr ⟨hq, hp, hs⟩)), fun i hiq hip his => hrest i hip hiq his⟩
    · exact ⟨Or.inr (Or.inr (Or.inl ⟨hq, hp, hs⟩)), fun i hiq hip his => hrest i hip hiq his⟩
    · exact ⟨Or.inr (Or.inl ⟨hq, hp, hs⟩), fun i hiq hip his => hrest i hip hiq his⟩
    · exact ⟨Or.inl ⟨hq, hp, hs⟩, fun i hiq hip his => hrest i hip hiq his⟩

/-- Disproof of the literal Lemma S3(iii) coordinate list (`supplement.tex:411–421`, Eq. `(S72)`):
at `d = 3`, `N = 4` (odd `d ≥ 3`, `N ≡ 1 (mod 3)`), `u = (2, 1, 1) ∈ U_{3,4,0}`, and
`(p, q) = (0, 1)`, `(r, s) = (0, 2)`, the vector `opS 0 1 (opS 0 2 |S_u⟩)` has nonzero coefficient
`12` on `(4, 0, 0)` (with `v_0 = u_0 + 2 = 4`), whereas every literal candidate in
`supplement.tex:417–420` has `v_0 ∈ {u_0 + 1, u_0 - 1} = {3, 1}`. -/
theorem literal_lemmaS3_case3_counterexample :
    ∃ u : WeightVec 3 4, u ∈ Uset 3 4 0 ∧
      opS (0 : ZMod 3) 1 (opS (0 : ZMod 3) 2 (symBasisVec u)) ∉
        Submodule.span ℂ (symBasisVec '' {v : WeightVec 3 4 |
          ((v.1 0 : ℤ) = u.1 0 + 1 ∧ (v.1 1 : ℤ) = u.1 1 - 2 ∧ (v.1 2 : ℤ) = u.1 2 + 1) ∨
          ((v.1 0 : ℤ) = u.1 0 + 1 ∧ v.1 1 = u.1 1 ∧ (v.1 2 : ℤ) = u.1 2 - 1) ∨
          ((v.1 0 : ℤ) = u.1 0 - 1 ∧ v.1 1 = u.1 1 ∧ (v.1 2 : ℤ) = u.1 2 + 1) ∨
          ((v.1 0 : ℤ) = u.1 0 - 1 ∧ (v.1 1 : ℤ) = u.1 1 + 2 ∧ (v.1 2 : ℤ) = u.1 2 - 1)}) := by
  let u : WeightVec 3 4 := ⟨fun i => if i = 0 then 2 else 1, by decide⟩
  let v4 : WeightVec 3 4 := ⟨fun i => if i = 0 then 4 else 0, by decide⟩
  refine ⟨u, by rw [mem_Uset_iff, weightedSum_def]; decide, fun hmem => ?_⟩
  have hzero : (symBasis 3 4).repr
      (opS (0 : ZMod 3) 1 (opS (0 : ZMod 3) 2 (symBasisVec u))) v4 = 0 := by
    have hle : Submodule.span ℂ (symBasisVec '' {v : WeightVec 3 4 |
        ((v.1 0 : ℤ) = u.1 0 + 1 ∧ (v.1 1 : ℤ) = u.1 1 - 2 ∧ (v.1 2 : ℤ) = u.1 2 + 1) ∨
        ((v.1 0 : ℤ) = u.1 0 + 1 ∧ v.1 1 = u.1 1 ∧ (v.1 2 : ℤ) = u.1 2 - 1) ∨
        ((v.1 0 : ℤ) = u.1 0 - 1 ∧ v.1 1 = u.1 1 ∧ (v.1 2 : ℤ) = u.1 2 + 1) ∨
        ((v.1 0 : ℤ) = u.1 0 - 1 ∧ (v.1 1 : ℤ) = u.1 1 + 2 ∧ (v.1 2 : ℤ) = u.1 2 - 1)}) ≤
        LinearMap.ker ((Finsupp.lapply v4).comp (symBasis 3 4).repr.toLinearMap) := by
      rw [Submodule.span_le]; rintro _ ⟨v, hv, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply, ← symBasis_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
      have hne : v ≠ v4 := by
        rintro rfl
        have hv0 : v4.1 0 = 4 := rfl
        have hu0 : u.1 0 = 2 := rfl
        simp only [Set.mem_ofPred_eq, hv0, hu0] at hv; omega
      simp [hne]
    exact hle hmem
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have hu2 : 0 < u.1 2 := by decide
  have hu0 : 0 < u.1 0 := by decide
  have hw1_1 : 0 < (stepWeight u 0 2 h02 hu2).1 1 := by simp only [stepWeight_apply, u]; decide
  have hw1_0 : 0 < (stepWeight u 0 2 h02 hu2).1 0 := by simp only [stepWeight_apply, u]; decide
  have hw2_1 : 0 < (stepWeight u 2 0 h02.symm hu0).1 1 := by simp only [stepWeight_apply, u]; decide
  have hw2_0 : 0 < (stepWeight u 2 0 h02.symm hu0).1 0 := by simp only [stepWeight_apply, u]; decide
  have hv4_eq : stepWeight (stepWeight u 0 2 h02 hu2) 0 1 h01 hw1_1 = v4 := by
    ext i; simp only [stepWeight_apply, u, v4]; fin_cases i <;> decide
  have hne2 : stepWeight (stepWeight u 0 2 h02 hu2) 1 0 h01.symm hw1_0 ≠ v4 := fun h => by
    have := congrArg (fun w : WeightVec 3 4 => w.1 0) h
    simp only [stepWeight_apply, u, v4] at this; revert this; decide
  have hne3 : stepWeight (stepWeight u 2 0 h02.symm hu0) 0 1 h01 hw2_1 ≠ v4 := fun h => by
    have := congrArg (fun w : WeightVec 3 4 => w.1 0) h
    simp only [stepWeight_apply, u, v4] at this; revert this; decide
  have hne4 : stepWeight (stepWeight u 2 0 h02.symm hu0) 1 0 h01.symm hw2_0 ≠ v4 := fun h => by
    have := congrArg (fun w : WeightVec 3 4 => w.1 0) h
    simp only [stepWeight_apply, u, v4] at this; revert this; decide
  rw [opS_symBasisVec h02] at hzero
  simp only [hu2, hu0, ↓reduceDIte, map_add, map_smul, opS_symBasisVec h01,
    hw1_1, hw1_0, hw2_1, hw2_0, hv4_eq] at hzero
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ← symBasis_apply, Module.Basis.repr_self, Finsupp.single_apply, ↓reduceIte, hne2, hne3,
    hne4, mul_zero, add_zero, mul_one] at hzero
  have hu0v : u.1 0 = 2 := rfl
  have hw10v : (stepWeight u 0 2 h02 hu2).1 0 = 3 := by simp only [stepWeight_apply, u]; decide
  simp only [hu0v, hw10v] at hzero; norm_num at hzero

/-- Corollary of Lemma S3 (`supplement.tex:384–427`): `flipOp Γ p q (flipOp Υ r s |S_u⟩)` lies
in the span of basis vectors at `ℓ¹` distance at most `4` from `u`. -/
theorem flipOp_flipOp_symBasisVec_mem_span {d N : ℕ} [NeZero d] (Γ Υ : FlipKind)
    {p q r s : ZMod d} (hpq : p ≠ q) (hrs : r ≠ s) (u : WeightVec d N) :
    flipOp Γ p q (flipOp Υ r s (symBasisVec u)) ∈
      Submodule.span ℂ (symBasisVec '' {v : WeightVec d N | l1Dist u v ≤ 4}) := by
  have hle : doubleStepTargets u p q r s ⊆ {v : WeightVec d N | l1Dist u v ≤ 4} := by
    intro v hv
    have hbound : ∀ a b c e : ZMod d,
        (∀ ξ, (v.1 ξ : ℤ) = (u.1 ξ : ℤ) + stepDelta a b ξ + stepDelta c e ξ) →
          l1Dist u v ≤ 4 := fun a b c e hveq => by
      have hsum_step : ∀ x y : ZMod d, ∑ ξ : ZMod d, Int.natAbs (stepDelta x y ξ) ≤ 2 :=
        fun x y => by
          calc ∑ ξ : ZMod d, Int.natAbs (stepDelta x y ξ)
              ≤ ∑ ξ : ZMod d, ((if ξ = x then 1 else 0) + (if ξ = y then 1 else 0)) :=
                Finset.sum_le_sum fun ξ _ => by simp only [stepDelta]; split_ifs <;> decide
            _ = 2 := by rw [Finset.sum_add_distrib]; simp
      calc l1Dist u v
          = ∑ ξ : ZMod d, Int.natAbs ((u.1 ξ : ℤ) - (v.1 ξ : ℤ)) := l1Dist_def u v
        _ ≤ ∑ ξ : ZMod d, (Int.natAbs (stepDelta a b ξ) + Int.natAbs (stepDelta c e ξ)) :=
            Finset.sum_le_sum fun ξ _ => by
              have hd : (u.1 ξ : ℤ) - (v.1 ξ : ℤ) = -(stepDelta a b ξ + stepDelta c e ξ) := by
                linarith [hveq ξ]
              rw [hd, Int.natAbs_neg]; exact Int.natAbs_add_le _ _
        _ = (∑ ξ : ZMod d, Int.natAbs (stepDelta a b ξ)) +
              (∑ ξ : ZMod d, Int.natAbs (stepDelta c e ξ)) := Finset.sum_add_distrib
        _ ≤ 2 + 2 := Nat.add_le_add (hsum_step a b) (hsum_step c e)
    rcases hv with h | h | h | h
    · exact hbound p q r s h
    · exact hbound q p r s h
    · exact hbound p q s r h
    · exact hbound q p s r h
  exact Submodule.span_mono (Set.image_mono hle)
    (flipOp_flipOp_symBasisVec_mem_span_doubleStepTargets Γ Υ hpq hrs u)

private noncomputable def unitCoeff {d N : ℕ} [NeZero d]
    (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) (u : WeightVec d N) : ℂ :=
  (symBasis d N).repr (C (logicalKet 0)) u *
    (Real.sqrt (Nat.multinomial Finset.univ u.1 : ℝ) : ℂ)

/-- Normalized weight measure `w_C(u) = |⟨S_u | 0̄⟩|² · multinomial(u)` of a code `C` on
`WeightVec d N`. -/
noncomputable def codeWeight {d N : ℕ} [NeZero d]
    (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) (u : WeightVec d N) : ℝ :=
  Complex.normSq ((symBasis d N).repr (C (logicalKet 0)) u) *
    (Nat.multinomial Finset.univ u.1 : ℝ)

/-- Definitional formula for `codeWeight`. -/
theorem codeWeight_def {d N : ℕ} [NeZero d]
    (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) (u : WeightVec d N) :
    codeWeight C u =
      Complex.normSq ((symBasis d N).repr (C (logicalKet 0)) u) *
        (Nat.multinomial Finset.univ u.1 : ℝ) := by
  rfl

/-- `codeWeight C u` is always nonnegative. -/
theorem codeWeight_nonneg {d N : ℕ} [NeZero d]
    (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) (u : WeightVec d N) : 0 ≤ codeWeight C u :=
  mul_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)

/-- `codeWeight C u` is strictly positive iff `u` lies in the support of `|0̄⟩`. -/
theorem codeWeight_pos_iff {d N : ℕ} [NeZero d]
    (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) (u : WeightVec d N) :
    0 < codeWeight C u ↔ u ∈ symSupport (C (logicalKet 0)) := by
  have hm : (0 : ℝ) < (Nat.multinomial Finset.univ u.1 : ℝ) :=
    Nat.cast_pos.mpr (Nat.multinomial_pos Finset.univ u.1)
  rw [mem_symSupport_iff, codeWeight_def]
  exact ⟨fun h h0 => by simp [h0] at h, fun h0 => mul_pos (Complex.normSq_pos.mpr h0) hm⟩

private theorem conj_mul_unitCoeff {d N : ℕ} [NeZero d]
    (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) (u : WeightVec d N) :
    starRingEnd ℂ (unitCoeff C u) * unitCoeff C u = (codeWeight C u : ℂ) := by
  rw [mul_comm, Complex.mul_conj]
  congr 1
  rw [codeWeight_def]
  dsimp only [unitCoeff]
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- Total `codeWeight` across all weight vectors equals `1`. -/
theorem sum_codeWeight_eq_one {d N : ℕ} [NeZero d]
    (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) : ∑ u : WeightVec d N, codeWeight C u = 1 := by
  have hnorm : ‖C (logicalKet 0)‖ = 1 := by
    rw [C.norm_map]
    have hsq : ‖logicalKet (d := d) 0‖ ^ 2 = 1 := by
      have h1 : ((‖logicalKet (d := d) 0‖ ^ 2 : ℝ) : ℂ) =
          ⟪logicalKet (d := d) 0, logicalKet (d := d) 0⟫_ℂ := by
        rw [Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (logicalKet (d := d) 0)).symm
      simp only [inner_logicalKet, ↓reduceIte] at h1
      exact Complex.ofReal_injective (by simpa using h1)
    nlinarith [norm_nonneg (logicalKet (d := d) 0)]
  have hsq : ∑ u : WeightVec d N, Complex.normSq (unitCoeff C u) = 1 := by
    rw [← norm_sum_symUnitVec_eq_one_iff Finset.univ (unitCoeff C)]
    simpa only [unitCoeff] using (eq_sum_symUnitVec_repr (C (logicalKet 0))) ▸ hnorm
  rw [← hsq]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [codeWeight_def]
  dsimp only [unitCoeff]
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _)]

private theorem multinomial_permWeight {d N : ℕ} [NeZero d] (σ : Equiv.Perm (ZMod d))
    (u : WeightVec d N) :
    Nat.multinomial Finset.univ (permWeight σ u).1 = Nat.multinomial Finset.univ u.1 := by
  have h1 := Nat.multinomial_spec Finset.univ (permWeight σ u).1
  have h2 := Nat.multinomial_spec Finset.univ u.1
  rw [(permWeight σ u).2] at h1
  rw [u.2] at h2
  have hprod :
      ∏ ξ : ZMod d, ((permWeight σ u).1 ξ).factorial = ∏ ξ : ZMod d, (u.1 ξ).factorial :=
    Fintype.prod_equiv σ _ _ fun ξ => by simp [permWeight_apply]
  rw [hprod] at h1
  exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun _ _ => Nat.factorial_pos _)
    (h1.trans h2.symm)

private theorem codeWeight_permWeight {d N : ℕ} [NeZero d]
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hdpe : IsDPI C)
    {σ : Equiv.Perm (ZMod d)} (hσ : σ 0 = 0) (u : WeightVec d N) :
    codeWeight C (permWeight σ u) = codeWeight C u := by
  rw [codeWeight_def, codeWeight_def, ((isDPI_iff C).mp hdpe).2 u σ hσ, multinomial_permWeight]

/-- Cyclic shift `u ↦ shiftWeight u k` is injective on `WeightVec d N`. -/
theorem shiftWeight_injective {d N : ℕ} [NeZero d] (k : ZMod d) :
    Function.Injective (fun u : WeightVec d N => shiftWeight u k) := fun u v h => by
  have h' : shiftWeight u k = shiftWeight v k := h
  calc
    u = shiftWeight (shiftWeight u k) (-k) := by
          rw [shiftWeight_shiftWeight, add_neg_cancel, shiftWeight_zero]
    _ = shiftWeight (shiftWeight v k) (-k) := by rw [h']
    _ = v := by rw [shiftWeight_shiftWeight, add_neg_cancel, shiftWeight_zero]

/-- Vanishing of `⟨T₁ ī, T₂ j̄⟩` from support-wise vanishing on shifted `symUnitVec` pairs. -/
theorem codeWord_inner_eq_zero_of_support {d N : ℕ} [NeZero d]
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C)
    {T₁ T₂ : symSpace d N →ₗ[ℂ] symSpace d N} {i j : ZMod d}
    (h0 : ∀ u ∈ symSupport (C (logicalKet 0)), ∀ v ∈ symSupport (C (logicalKet 0)),
      ⟪T₁ (symUnitVec (shiftWeight u i)), T₂ (symUnitVec (shiftWeight v j))⟫_ℂ = 0) :
    ⟪T₁ (C (logicalKet i)), T₂ (C (logicalKet j))⟫_ℂ = 0 := by
  rw [codeWord_eq_sum_symUnitVec hC i, codeWord_eq_sum_symUnitVec hC j, map_sum, map_sum,
    sum_inner]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right]
  by_cases hu : u ∈ symSupport (C (logicalKet 0))
  · by_cases hv : v ∈ symSupport (C (logicalKet 0))
    · rw [h0 u hu v hv, mul_zero, mul_zero]
    · rw [mem_symSupport_iff, not_not] at hv; simp [hv]
  · rw [mem_symSupport_iff, not_not] at hu; simp [hu]

/-- Diagonal reduction of `⟨T₁ k̄, T₂ k̄⟩` to a `codeWeight`-weighted sum when off-diagonal support
terms vanish. -/
theorem codeWord_inner_diag_sum {d N : ℕ} [NeZero d]
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C)
    {T₁ T₂ : symSpace d N →ₗ[ℂ] symSpace d N} (k : ZMod d)
    (h0 : ∀ u ∈ symSupport (C (logicalKet 0)), ∀ v ∈ symSupport (C (logicalKet 0)),
      u ≠ v → ⟪T₁ (symUnitVec (shiftWeight u k)), T₂ (symUnitVec (shiftWeight v k))⟫_ℂ = 0) :
    ⟪T₁ (C (logicalKet k)), T₂ (C (logicalKet k))⟫_ℂ =
      ∑ u : WeightVec d N, (codeWeight C u : ℂ) *
        ⟪T₁ (symUnitVec (shiftWeight u k)), T₂ (symUnitVec (shiftWeight u k))⟫_ℂ := by
  rw [codeWord_eq_sum_symUnitVec hC k, map_sum, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [inner_sum, Finset.sum_eq_single u]
  · rw [map_smul, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
    change (starRingEnd ℂ (unitCoeff C u) * unitCoeff C u) * _ = _
    rw [conj_mul_unitCoeff]
  · intro v _ hvu
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right]
    by_cases hu : u ∈ symSupport (C (logicalKet 0))
    · by_cases hv : v ∈ symSupport (C (logicalKet 0))
      · rw [h0 u hu v hv hvu.symm, mul_zero, mul_zero]
      · rw [mem_symSupport_iff, not_not] at hv; simp [hv]
    · rw [mem_symSupport_iff, not_not] at hu; simp [hu]
  · intro h; exact absurd (Finset.mem_univ u) h

/-- Expectation value `⟨k̄ | D̃^{(ℓ)} | k̄⟩` expressed in terms of `codeWeight C`. -/
theorem inner_codeWord_opD {d N : ℕ} [NeZero d]
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (k l : ZMod d) :
    ⟪C (logicalKet k), opD l (C (logicalKet k))⟫_ℂ =
      ((∑ u : WeightVec d N,
        codeWeight C u * ((u.1 (l - k) : ℝ) - (u.1 (l + 1 - k) : ℝ)) : ℝ) : ℂ) := by
  have hsum := codeWord_inner_diag_sum hC (T₁ := LinearMap.id) (T₂ := opD l) k fun u _ v _ huv => by
    simp only [LinearMap.id_coe, id_eq, inner_symUnitVec_opD_symUnitVec]
    simp [(shiftWeight_injective k).ne huv]
  simp only [LinearMap.id_coe, id_eq] at hsum
  rw [hsum]
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [inner_symUnitVec_opD_symUnitVec, ↓reduceIte, shiftWeight_apply]

/-- Quadratic expectation `⟨D̃^{(p)} k̄ | D̃^{(q)} k̄⟩` expressed in terms of `codeWeight C`. -/
theorem inner_opD_opD_codeWord {d N : ℕ} [NeZero d]
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (k p q : ZMod d) :
    ⟪opD p (C (logicalKet k)), opD q (C (logicalKet k))⟫_ℂ =
      ((∑ u : WeightVec d N, codeWeight C u *
        (((u.1 (p - k) : ℝ) - (u.1 (p + 1 - k) : ℝ)) *
          ((u.1 (q - k) : ℝ) - (u.1 (q + 1 - k) : ℝ))) : ℝ) : ℂ) := by
  rw [codeWord_inner_diag_sum hC (T₁ := opD p) (T₂ := opD q) k fun u _ v _ huv => by
    simp only [inner_opD_opD_symUnitVec]
    simp [(shiftWeight_injective k).ne huv]]
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [inner_opD_opD_symUnitVec, ↓reduceIte, shiftWeight_apply]

/-- Diagonal reduction for `⟨flipOp Γ p q k̄ | flipOp Υ r s k̄⟩` when `C` is sparse. -/
theorem inner_flipOp_flipOp_codeWord_of_sparse {d N : ℕ} [NeZero d]
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (hsp : IsSparse C)
    (Γ Υ : FlipKind) {p q r s : ZMod d} (hpq : p ≠ q) (hrs : r ≠ s) (k : ZMod d) :
    ⟪flipOp Γ p q (C (logicalKet k)), flipOp Υ r s (C (logicalKet k))⟫_ℂ =
      ∑ u : WeightVec d N, (codeWeight C u : ℂ) *
        ⟪flipOp Γ p q (symUnitVec (shiftWeight u k)),
          flipOp Υ r s (symUnitVec (shiftWeight u k))⟫_ℂ := by
  refine codeWord_inner_diag_sum hC k fun u hu v hv huv => ?_
  have hdist : 4 < l1Dist (shiftWeight u k) (shiftWeight v k) := by
    rw [l1Dist_shiftWeight]
    simpa [shiftWeight_zero] using ((isSparse_iff C).mp hsp).2 u hu v hv 0 (Or.inl huv)
  exact inner_flipOp_flipOp_symUnitVec_eq_zero_of_lt Γ Υ hpq hrs hdist

/-! ### Section 2: Sparsity and Theorem 6 -/

/-- First part of Theorem 6 (`ms.tex:367–369`, `supplement.tex:442–460`): a sparse covariant code
satisfies `(C1)`. -/
theorem sparse_condC1 {d N : ℕ} [NeZero d] {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (hC : IsQuditCode C) (hsp : IsSparse C) : CondC1 C := by
  rw [condC1_iff]
  intro i j hij n hn1 hnd
  have h0n : (0 : ZMod d) ≠ (n : ZMod d) := by
    simpa using zmod_cast_ne_of_ne_lt (a := 0) (b := n)
      (Nat.pos_of_ne_zero (NeZero.ne d)) (by omega) (by omega)
  refine codeWord_inner_eq_zero_of_support hC (T₁ := LinearMap.id) (T₂ := opS 0 n)
    fun u hu v hv => ?_
  have hdist : l1Dist (shiftWeight u i) (shiftWeight v j) ≠ 2 := by
    rw [l1Dist_shiftWeight_both]
    have hlt := ((isSparse_iff C).mp hsp).2 u hu v hv (j - i) (Or.inr (sub_ne_zero.mpr hij.symm))
    omega
  have h0 := inner_symUnitVec_flipOp_eq_zero_of_ne (d := d) (N := N) .sym h0n hdist
  simpa [flipOp_sym] using h0

/-- Second part of Theorem 6 (`ms.tex:367–369`, `supplement.tex:463–476`): a sparse covariant
code satisfies `(C2)` for all distinct error pairs `(p, q) ≠ (r, s)`. -/
theorem sparse_condC2Pair_ne {d N : ℕ} [NeZero d] {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (hC : IsQuditCode C) (hsp : IsSparse C) (Γ Υ : FlipKind) {p q r s : ℕ}
    (hpq : p < q) (hq : q < d) (hrs : r < s) (hs : s < d) (hne : (p, q) ≠ (r, s)) :
    CondC2Pair C Γ Υ p q r s := by
  rw [condC2Pair_iff]
  refine ⟨0, fun i j => ?_⟩
  have hpqZ : (p : ZMod d) ≠ (q : ZMod d) :=
    zmod_cast_ne_of_ne_lt (lt_trans hpq hq) hq (ne_of_lt hpq)
  have hrsZ : (r : ZMod d) ≠ (s : ZMod d) :=
    zmod_cast_ne_of_ne_lt (lt_trans hrs hs) hs (ne_of_lt hrs)
  have hzero : ⟪flipOp Γ (p : ZMod d) (q : ZMod d) (C (logicalKet i)),
      flipOp Υ (r : ZMod d) (s : ZMod d) (C (logicalKet j))⟫_ℂ = 0 := by
    refine codeWord_inner_eq_zero_of_support hC fun u hu v hv => ?_
    by_cases hij : i = j
    · subst hij
      by_cases huv : u = v
      · subst huv
        exact inner_flipOp_flipOp_symUnitVec_ne_pair Γ Υ hpq hq hrs hs hne _
      · have hdist : 4 < l1Dist (shiftWeight u i) (shiftWeight v i) := by
          rw [l1Dist_shiftWeight]
          simpa [shiftWeight_zero] using ((isSparse_iff C).mp hsp).2 u hu v hv 0 (Or.inl huv)
        exact inner_flipOp_flipOp_symUnitVec_eq_zero_of_lt Γ Υ hpqZ hrsZ hdist
    · have hdist : 4 < l1Dist (shiftWeight u i) (shiftWeight v j) := by
        rw [l1Dist_shiftWeight_both]
        exact ((isSparse_iff C).mp hsp).2 u hu v hv (j - i) (Or.inr (sub_ne_zero.mpr (Ne.symm hij)))
      exact inner_flipOp_flipOp_symUnitVec_eq_zero_of_lt Γ Υ hpqZ hrsZ hdist
  rw [hzero]
  split_ifs <;> rfl

/-- Bonus part of Theorem 6 needed for Theorem 5: a sparse covariant code satisfies `(C5)`. -/
theorem sparse_condC5 {d N : ℕ} [NeZero d] {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (hC : IsQuditCode C) (hsp : IsSparse C) : CondC5 C := by
  rw [condC5_iff]
  intro Γ p q l hpq hq _ i j hij
  have hpqZ : (p : ZMod d) ≠ (q : ZMod d) :=
    zmod_cast_ne_of_ne_lt (lt_trans hpq hq) hq (ne_of_lt hpq)
  refine codeWord_inner_eq_zero_of_support hC fun u hu v hv => ?_
  have hdist : l1Dist (shiftWeight u i) (shiftWeight v j) ≠ 2 := by
    rw [l1Dist_shiftWeight_both]
    have hlt := ((isSparse_iff C).mp hsp).2 u hu v hv (j - i) (Or.inr (sub_ne_zero.mpr hij.symm))
    omega
  exact inner_flipOp_opD_symUnitVec_eq_zero_of_ne Γ hpqZ (l : ZMod d) hdist

/-- Combined Theorem 6 (`ms.tex:367–369`, `supplement.tex:431–477`) together with `(C5)`:
every sparse covariant code satisfies `(C1)`, `(C2)` for `(p, q) ≠ (r, s)`, and `(C5)`. -/
theorem sparse_condC1_condC2_ne_condC5 {d N : ℕ} [NeZero d]
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (hsp : IsSparse C) :
    CondC1 C ∧
      (∀ (Γ Υ : FlipKind) (p q r s : ℕ),
        p < q → q < d → r < s → s < d → (p, q) ≠ (r, s) → CondC2Pair C Γ Υ p q r s) ∧
      CondC5 C :=
  ⟨sparse_condC1 hC hsp,
    fun Γ Υ _ _ _ _ hpq hq hrs hs hne => sparse_condC2Pair_ne hC hsp Γ Υ hpq hq hrs hs hne,
    sparse_condC5 hC hsp⟩

/-! ### Section 3: Doubly permutation-invariant codes and `DSym^N(ℂ^d)` equivalence -/

/-- Permuting coordinates by the identity leaves a weight vector unchanged. -/
theorem permWeight_one {d N : ℕ} [NeZero d] (u : WeightVec d N) :
    permWeight (1 : Equiv.Perm (ZMod d)) u = u := by
  ext ξ; simp [permWeight_apply]

/-- Permuting coordinates by `σ * τ` composes the coordinate permutations `σ` and `τ`. -/
theorem permWeight_mul {d N : ℕ} [NeZero d] (σ τ : Equiv.Perm (ZMod d))
    (u : WeightVec d N) : permWeight (σ * τ) u = permWeight τ (permWeight σ u) := by
  ext ξ; simp [permWeight_apply, Equiv.Perm.mul_apply]

/-- Reflexivity of `permRel`. -/
theorem permRel_refl {d N : ℕ} [NeZero d] (u : WeightVec d N) : permRel u u :=
  (permRel_iff _ _).mpr ⟨1, rfl, (permWeight_one u).symm⟩

/-- Symmetry of `permRel`. -/
theorem permRel_symm {d N : ℕ} [NeZero d] {u v : WeightVec d N} (h : permRel u v) :
    permRel v u := by
  rw [permRel_iff] at h ⊢
  rcases h with ⟨σ, hσ, rfl⟩
  refine ⟨σ⁻¹, by simpa using (congrArg σ.symm hσ).symm, ?_⟩
  rw [← permWeight_mul, mul_inv_cancel, permWeight_one]

/-- Transitivity of `permRel`. -/
theorem permRel_trans {d N : ℕ} [NeZero d] {u v w : WeightVec d N}
    (h1 : permRel u v) (h2 : permRel v w) : permRel u w := by
  rw [permRel_iff] at h1 h2 ⊢
  rcases h1 with ⟨σ₁, hσ₁, rfl⟩
  rcases h2 with ⟨σ₂, hσ₂, rfl⟩
  exact ⟨σ₁ * σ₂, by simp [Equiv.Perm.mul_apply, hσ₂, hσ₁], (permWeight_mul σ₁ σ₂ u).symm⟩

/-- `permRel` is an equivalence relation on `WeightVec d N` (`ms.tex:391`). -/
theorem permRel_equivalence (d N : ℕ) [NeZero d] :
    Equivalence (permRel (d := d) (N := N)) :=
  ⟨permRel_refl, @permRel_symm d N _, @permRel_trans d N _⟩

/-- `Vset d N` is closed under permuting nonzero coordinates (`permWeight`). -/
theorem permWeight_mem_Vset_of_mem {d N : ℕ} [NeZero d] {σ : Equiv.Perm (ZMod d)}
    (hσ : σ 0 = 0) {v : WeightVec d N} (hv : v ∈ Vset d N) : permWeight σ v ∈ Vset d N := by
  rw [mem_Vset_iff] at hv ⊢
  intro i j hi hj
  simp only [permWeight_apply]
  exact hv (σ i) (σ j) (fun h => hi (σ.injective (h.trans hσ.symm)))
    (fun h => hj (σ.injective (h.trans hσ.symm)))

/-- Permuting nonzero coordinates of `v ∈ Vset d N` preserves `weightedSum`. -/
theorem weightedSum_permWeight_of_mem_Vset {d N : ℕ} [NeZero d] {σ : Equiv.Perm (ZMod d)}
    (hσ : σ 0 = 0) {v : WeightVec d N} (hv : v ∈ Vset d N) :
    weightedSum (permWeight σ v) = weightedSum v := by
  rw [weightedSum_def, weightedSum_def]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hσξ : σ ξ ≠ 0 := fun h => hξ (σ.injective (h.trans hσ.symm))
    rw [permWeight_apply, (mem_Vset_iff.mp hv) (σ ξ) ξ hσξ hξ]

/-- `Wset d N` is closed under `permWeight` for permutations fixing `0`. -/
theorem permWeight_mem_Wset_of_mem {d N : ℕ} [NeZero d] {σ : Equiv.Perm (ZMod d)}
    (hσ : σ 0 = 0) {w : WeightVec d N} (hw : w ∈ Wset d N) : permWeight σ w ∈ Wset d N := by
  rw [mem_Wset_iff, mem_Uset_iff] at hw ⊢
  exact ⟨permWeight_mem_Vset_of_mem hσ hw.1,
    (weightedSum_permWeight_of_mem_Vset hσ hw.1).trans hw.2⟩

theorem mem_orbitR_self {d N : ℕ} [NeZero d] (v : WeightVec d N) : v ∈ orbitR v :=
  mem_orbitR_iff.mpr (permRel_refl v)

theorem orbitR_eq_orbitR_iff {d N : ℕ} [NeZero d] (u v : WeightVec d N) :
    orbitR u = orbitR v ↔ permRel u v := by
  constructor
  · intro h
    exact mem_orbitR_iff.mp (h ▸ mem_orbitR_self v)
  · intro huv
    ext w
    rw [mem_orbitR_iff, mem_orbitR_iff]
    exact ⟨fun huw => permRel_trans (permRel_symm huv) huw, fun hvw => permRel_trans huv hvw⟩

/-- Symmetric-basis coefficients of the doubly permutation-invariant vector `dpiVec v`. -/
theorem symBasis_repr_dpiVec {d N : ℕ} [NeZero d] (v u : WeightVec d N) :
    (symBasis d N).repr (dpiVec v) u = if u ∈ orbitR v then 1 else 0 := by
  rw [dpiVec_def]
  have hsum : ∀ (S : Finset (WeightVec d N)) (g : WeightVec d N → symSpace d N),
      (symBasis d N).repr (∑ w ∈ S, g w) u = ∑ w ∈ S, (symBasis d N).repr (g w) u := by
    intro S g
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, map_add, Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]
  rw [hsum]
  by_cases hu : u ∈ orbitR v
  · simp only [hu, ↓reduceIte]
    rw [Finset.sum_eq_single u]
    · rw [← symBasis_apply u, Module.Basis.repr_self, Finsupp.single_eq_same]
    · intro w _ hwu
      rw [← symBasis_apply w, Module.Basis.repr_self, Finsupp.single_eq_of_ne hwu.symm]
    · intro h; exact absurd hu h
  · simp only [hu, ↓reduceIte]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hwu : u ≠ w := fun h => hu (h ▸ hw)
    rw [← symBasis_apply w, Module.Basis.repr_self, Finsupp.single_eq_of_ne hwu]

private theorem opZ_eq_self_of_symSupport_subset_Uset {d N : ℕ} [NeZero d] {ψ : symSpace d N}
    (hsub : symSupport ψ ⊆ Uset d N 0) : opZ d N ψ = ψ := by
  have hsum : ψ = ∑ u : WeightVec d N, (symBasis d N).repr ψ u • symBasisVec u := by
    simpa [symBasis_apply] using ((symBasis d N).sum_repr ψ).symm
  conv_lhs => rw [hsum, map_sum]
  conv_rhs => rw [hsum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u ∈ symSupport ψ
  · rw [map_smul, opZ_symBasisVec, mem_Uset_iff.mp (hsub hu), WeylHeisenberg.rootOfUnity_zero,
      one_smul]
  · rw [mem_symSupport_iff, not_not] at hu; simp [hu]

/-- Equivalence between `opZ`-fixed states and states supported in `Uset d N 0`. -/
theorem opZ_eq_self_iff_symSupport_subset_Uset {d N : ℕ} [NeZero d] (ψ : symSpace d N) :
    opZ d N ψ = ψ ↔ symSupport ψ ⊆ Uset d N 0 :=
  ⟨symSupport_codeWord_zero_subset_Uset, opZ_eq_self_of_symSupport_subset_Uset⟩

private theorem exists_orbit_reps_of_subset {d N : ℕ} [NeZero d] (P : WeightVec d N → Prop)
    (hclosed : ∀ {σ : Equiv.Perm (ZMod d)}, σ 0 = 0 → ∀ {w}, P w → P (permWeight σ w)) :
    ∃ reps : Finset (WeightVec d N),
      (∀ r ∈ reps, P r) ∧
      (∀ r₁ ∈ reps, ∀ r₂ ∈ reps, r₁ ≠ r₂ → Disjoint (orbitR r₁) (orbitR r₂)) ∧
      (∀ w, P w → ∃! r ∈ reps, permRel r w) := by
  classical
  let Sset : Setoid (WeightVec d N) := ⟨permRel, permRel_equivalence d N⟩
  let reps : Finset (WeightVec d N) :=
    (Finset.univ.filter P).image fun w => Quotient.out (Quotient.mk Sset w)
  refine ⟨reps, ?_, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨w, hw, rfl⟩
    have hrel : permRel w (Quotient.out (Quotient.mk Sset w)) :=
      Quotient.exact (Quotient.out_eq (Quotient.mk Sset w)).symm
    rw [permRel_iff] at hrel
    rcases hrel with ⟨σ, hσ, heq⟩
    exact heq ▸ hclosed hσ (Finset.mem_filter.mp hw).2
  · intro r₁ hr₁ r₂ hr₂ hne
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    apply hne
    rcases Finset.mem_image.mp hr₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨u₂, _, rfl⟩
    have hq : Quotient.mk Sset (Quotient.out (Quotient.mk Sset u₁)) =
        Quotient.mk Sset (Quotient.out (Quotient.mk Sset u₂)) :=
      Quotient.sound (permRel_trans (mem_orbitR_iff.mp hw₁) (permRel_symm (mem_orbitR_iff.mp hw₂)))
    rw [Quotient.out_eq, Quotient.out_eq] at hq
    exact congrArg Quotient.out hq
  · intro w hw
    refine ⟨Quotient.out (Quotient.mk Sset w),
      ⟨Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩, rfl⟩,
        Quotient.exact (Quotient.out_eq (Quotient.mk Sset w))⟩, ?_⟩
    rintro r ⟨hr, hrw⟩
    rcases Finset.mem_image.mp hr with ⟨u, _, rfl⟩
    have hrel : permRel (Quotient.out (Quotient.mk Sset u))
        (Quotient.out (Quotient.mk Sset w)) :=
      permRel_trans hrw (permRel_symm (Quotient.exact (Quotient.out_eq (Quotient.mk Sset w))))
    have hq : Quotient.mk Sset (Quotient.out (Quotient.mk Sset u)) =
        Quotient.mk Sset (Quotient.out (Quotient.mk Sset w)) := Quotient.sound hrel
    rw [Quotient.out_eq, Quotient.out_eq] at hq
    exact congrArg Quotient.out hq

private theorem sum_orbitR_eq_of_permInvariant {d N : ℕ} [NeZero d] (ψ : symSpace d N)
    {reps : Finset (WeightVec d N)}
    (hdisj : ∀ r₁ ∈ reps, ∀ r₂ ∈ reps, r₁ ≠ r₂ → Disjoint (orbitR r₁) (orbitR r₂))
    (hinv : ∀ (u : WeightVec d N) (σ : Equiv.Perm (ZMod d)), σ 0 = 0 →
      (symBasis d N).repr ψ (permWeight σ u) = (symBasis d N).repr ψ u)
    (hcover : ∀ w ∈ symSupport ψ, ∃ r ∈ reps, permRel r w) :
    ψ = ∑ r ∈ reps, (symBasis d N).repr ψ r • dpiVec r := by
  have hsum : ψ = ∑ w : WeightVec d N, (symBasis d N).repr ψ w • symBasisVec w := by
    simpa [symBasis_apply] using ((symBasis d N).sum_repr ψ).symm
  have hrhs :
      ∑ r ∈ reps, (symBasis d N).repr ψ r • dpiVec r =
        ∑ w ∈ reps.biUnion orbitR, (symBasis d N).repr ψ w • symBasisVec w := by
    have hstep :
        ∑ r ∈ reps, (symBasis d N).repr ψ r • dpiVec r =
          ∑ r ∈ reps, ∑ w ∈ orbitR r, (symBasis d N).repr ψ w • symBasisVec w := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [dpiVec_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwrel := mem_orbitR_iff.mp hw
      rw [permRel_iff] at hwrel
      rcases hwrel with ⟨σ, hσ, rfl⟩
      rw [hinv r σ hσ]
    rw [hstep, Finset.sum_biUnion hdisj]
  rw [hrhs]
  conv_lhs => rw [hsum]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
  by_cases hw_supp : w ∈ symSupport ψ
  · exfalso
    apply hw
    rw [Finset.mem_biUnion]
    obtain ⟨r, hr, hrw⟩ := hcover w hw_supp
    exact ⟨r, hr, mem_orbitR_iff.mpr hrw⟩
  · rw [mem_symSupport_iff, not_not] at hw_supp; simp [hw_supp]

/-- Membership characterization for `dsymSpace d N = DSym^N(ℂ^d)` (`ms.tex:398–400`). -/
theorem mem_dsymSpace_iff {d N : ℕ} [NeZero d] (ψ : symSpace d N) :
    ψ ∈ dsymSpace d N ↔
      symSupport ψ ⊆ Vset d N ∧
        ∀ (u : WeightVec d N) (σ : Equiv.Perm (ZMod d)), σ 0 = 0 →
          (symBasis d N).repr ψ (permWeight σ u) = (symBasis d N).repr ψ u := by
  classical
  constructor
  · intro hψ
    rw [dsymSpace_def] at hψ
    induction hψ using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨v, hv, rfl⟩
      refine ⟨fun u hu => ?_, fun u σ hσ => ?_⟩
      · rw [mem_symSupport_iff, symBasis_repr_dpiVec] at hu
        have huorb : u ∈ orbitR v := by by_contra h; simp [h] at hu
        have hrel := mem_orbitR_iff.mp huorb
        rw [permRel_iff] at hrel
        rcases hrel with ⟨σ, hσ, rfl⟩
        exact permWeight_mem_Vset_of_mem hσ hv
      · rw [symBasis_repr_dpiVec, symBasis_repr_dpiVec]
        have hiff : permWeight σ u ∈ orbitR v ↔ u ∈ orbitR v := by
          rw [mem_orbitR_iff, mem_orbitR_iff]
          have hrel : permRel u (permWeight σ u) := (permRel_iff _ _).mpr ⟨σ, hσ, rfl⟩
          exact ⟨fun h => permRel_trans h (permRel_symm hrel), fun h => permRel_trans h hrel⟩
        simp [hiff]
    | zero =>
      refine ⟨fun u hu => ?_, fun u σ _ => by simp⟩
      rw [mem_symSupport_iff, map_zero, Finsupp.zero_apply] at hu
      exact absurd rfl hu
    | add x y _ _ hx hy =>
      refine ⟨fun u hu => ?_, fun u σ hσ => ?_⟩
      · rw [mem_symSupport_iff, map_add, Finsupp.coe_add, Pi.add_apply] at hu
        by_cases hx0 : (symBasis d N).repr x u = 0
        · rw [hx0, zero_add] at hu; exact hy.1 (mem_symSupport_iff.mpr hu)
        · exact hx.1 (mem_symSupport_iff.mpr hx0)
      · simp only [map_add, Finsupp.coe_add, Pi.add_apply, hx.2 u σ hσ, hy.2 u σ hσ]
    | smul c x _ hx =>
      refine ⟨fun u hu => ?_, fun u σ hσ => ?_⟩
      · rw [mem_symSupport_iff, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hu
        exact hx.1 (mem_symSupport_iff.mpr (right_ne_zero_of_mul hu))
      · simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hx.2 u σ hσ]
  · rintro ⟨hV, hinv⟩
    obtain ⟨reps, hreps_mem, hreps_disj, hreps_uniq⟩ :=
      exists_orbit_reps_of_subset (fun w : WeightVec d N => w ∈ Vset d N)
        fun {_} hσ {_} hw => permWeight_mem_Vset_of_mem hσ hw
    have hψ_eq := sum_orbitR_eq_of_permInvariant ψ hreps_disj hinv fun w hw => by
      obtain ⟨r, ⟨hr, hrw⟩, _⟩ := hreps_uniq w (hV hw)
      exact ⟨r, hr, hrw⟩
    rw [hψ_eq, dsymSpace_def]
    exact Submodule.sum_mem _ fun r hr =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hreps_mem r hr, rfl⟩)

/-- A code satisfies `IsDPI` (Eq. `(37)`, `ms.tex:407–410`) iff `|0̄⟩` is fixed by `Z̄_d` and
belongs to `DSym^N(ℂ^d)`. (Unlike the prose in Eq. `(36)`, `ms.tex:402–406`, `opX` does not
preserve `DSym^N(ℂ^d)`; see `exists_dpi_codeWord_one_not_mem_dsymSpace`.) -/
theorem isDPI_iff_opZ_and_mem_dsymSpace {d N : ℕ} [NeZero d]
    (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) :
    IsDPI C ↔ opZ d N (C (logicalKet 0)) = C (logicalKet 0) ∧
      C (logicalKet 0) ∈ dsymSpace d N := by
  rw [isDPI_iff, mem_dsymSpace_iff, opZ_eq_self_iff_symSupport_subset_Uset]
  constructor
  · rintro ⟨hW, hinv⟩
    exact ⟨fun u hu => (mem_Wset_iff.mp (hW hu)).2,
      fun u hu => (mem_Wset_iff.mp (hW hu)).1, hinv⟩
  · rintro ⟨hU, hV, hinv⟩
    exact ⟨fun u hu => mem_Wset_iff.mpr ⟨hV hu, hU hu⟩, hinv⟩

/-- Characterization of DPI in terms of `U_{d,N,0}` support and `DSym^N(ℂ^d)` membership. -/
theorem isDPI_iff_support_Uset_and_mem_dsymSpace {d N : ℕ} [NeZero d]
    (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) :
    IsDPI C ↔ symSupport (C (logicalKet 0)) ⊆ Uset d N 0 ∧
      C (logicalKet 0) ∈ dsymSpace d N := by
  rw [isDPI_iff_opZ_and_mem_dsymSpace, opZ_eq_self_iff_symSupport_subset_Uset]

/-- For a covariant qudit code (`IsQuditCode C`), `IsDPI C` holds iff `|0̄⟩ ∈ DSym^N(ℂ^d)`. -/
theorem isDPI_iff_codeWord_zero_mem_dsymSpace {d N : ℕ} [NeZero d]
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) :
    IsDPI C ↔ C (logicalKet 0) ∈ dsymSpace d N := by
  rw [isDPI_iff_opZ_and_mem_dsymSpace, and_iff_right ((isQuditCode_iff C).mp hC).1]

/-- Disproof of the literal `range C ⊆ DSym^N(ℂ^d)` equivalence (`ms.tex:402–411`, Eqs. `(36)`–
`(37)`): at `d = 3`, `N = 4` (odd `d ≥ 3`, `N ≡ 1 (mod 3)`), the covariant DPI code generated by
`|0̄⟩ = |S_{(4,0,0)}⟩` satisfies `|0̄⟩ ∈ DSym^4(ℂ^3)` yet `|1̄⟩ = |S_{(0,4,0)}⟩ ∉ DSym^4(ℂ^3)`,
because swapping coordinates `1` and `2` maps `(0, 4, 0)` to `(0, 0, 4)`. -/
theorem exists_dpi_codeWord_one_not_mem_dsymSpace :
    ∃ C : QuditSpace 3 →ₗᵢ[ℂ] symSpace 3 4,
      IsQuditCode C ∧ IsDPI C ∧
        C (logicalKet 0) ∈ dsymSpace 3 4 ∧ C (logicalKet 1) ∉ dsymSpace 3 4 := by
  let u0 : WeightVec 3 4 := ⟨fun i => if i = 0 then 4 else 0, by decide⟩
  have hN : Nat.Coprime 4 3 := by decide
  have hZ : opZ 3 4 (symUnitVec u0) = symUnitVec u0 := by
    rw [opZ_symUnitVec]
    have hw : weightedSum u0 = 0 := by rw [weightedSum_def]; decide
    rw [hw, WeylHeisenberg.rootOfUnity_zero, one_smul]
  let C := mkCodeFromZero hN (symUnitVec u0) ((symUnitVec_orthonormal 3 4).1 u0) hZ
  have hC : IsQuditCode C := mkCodeFromZero_isQuditCode hN _ _ hZ
  have hC0 : C (logicalKet 0) = symUnitVec u0 := by
    rw [mkCodeFromZero_apply_logicalKet]; simp
  have hfix : ∀ τ : Equiv.Perm (ZMod 3), τ 0 = 0 → permWeight τ u0 = u0 := fun τ hτ => by
    ext i; simp only [permWeight_apply, u0]
    have h0 : τ i = 0 ↔ i = 0 := ⟨fun h => τ.injective (h.trans hτ.symm), fun h => by rw [h, hτ]⟩
    simp [h0]
  have hmem0 : C (logicalKet 0) ∈ dsymSpace 3 4 := by
    rw [hC0, mem_dsymSpace_iff]
    refine ⟨fun w hw => ?_, fun w σ hσ => ?_⟩
    · rw [mem_symSupport_iff, symBasis_repr_symUnitVec] at hw
      have hwu : w = u0 := by by_contra hne; simp [hne] at hw
      subst hwu; rw [mem_Vset_iff]; decide
    · have hinv : ∀ x : ZMod 3, σ (σ⁻¹ x) = x := σ.apply_symm_apply
      have hiff : permWeight σ w = u0 ↔ w = u0 := by
        constructor
        · intro h; ext i
          have hi := congrArg (fun x : WeightVec 3 4 => x.1 (σ⁻¹ i)) h
          simp only [permWeight_apply, hinv] at hi
          have h0 : σ⁻¹ i = 0 ↔ i = 0 :=
            ⟨fun h' => by rw [← hinv i, h', hσ],
             fun h' => σ.injective (by rw [hinv, h', hσ])⟩
          simpa only [u0, h0] using hi
        · intro h; rw [h, hfix σ hσ]
      simp only [symBasis_repr_symUnitVec, hiff]
  refine ⟨C, hC, (isDPI_iff_codeWord_zero_mem_dsymSpace hC).mpr hmem0, hmem0, fun hmem1 => ?_⟩
  have hC1 : C (logicalKet 1) = symUnitVec (shiftWeight u0 1) := by
    rw [mkCodeFromZero_apply_logicalKet, opX_pow_symUnitVec]; simp
  rw [hC1, mem_dsymSpace_iff] at hmem1
  have heq := hmem1.2 (shiftWeight u0 1) (Equiv.swap (1 : ZMod 3) 2) (by decide)
  have hne : permWeight (Equiv.swap (1 : ZMod 3) 2) (shiftWeight u0 1) ≠ shiftWeight u0 1 :=
    fun h => by
      have h1 := congrArg (fun w : WeightVec 3 4 => w.1 1) h
      simp only [permWeight_apply, shiftWeight_apply, u0] at h1; revert h1; decide
  simp only [symBasis_repr_symUnitVec, ↓reduceIte, hne] at heq
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.multinomial_pos _ _))))) heq.symm

/-- Existence of a finite set of `permRel`-orbit representatives inside `W_{d,N}`. -/
theorem exists_Wset_orbit_reps (d N : ℕ) [NeZero d] :
    ∃ reps : Finset (WeightVec d N),
      (∀ w ∈ reps, w ∈ Wset d N) ∧
      (∀ w ∈ Wset d N, ∃! r ∈ reps, permRel r w) := by
  obtain ⟨reps, hmem, _, huniq⟩ :=
    exists_orbit_reps_of_subset (fun w : WeightVec d N => w ∈ Wset d N)
      fun {_} hσ {_} hw => permWeight_mem_Wset_of_mem hσ hw
  exact ⟨reps, hmem, huniq⟩

/-- Orbit-representative characterization of DPI codes (`ms.tex:406–411`): `IsDPI C` holds iff
`|0̄⟩ = ∑ w ∈ reps, α w • ||S_w⟩⟩` for a chosen set `reps ⊆ W_{d,N}` of orbit representatives. -/
theorem isDPI_iff_exists_coeff {d N : ℕ} [NeZero d]
    (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) {reps : Finset (WeightVec d N)}
    (hsub : ∀ w ∈ reps, w ∈ Wset d N)
    (huniq : ∀ w ∈ Wset d N, ∃! r ∈ reps, permRel r w) :
    IsDPI C ↔ ∃ α : WeightVec d N → ℂ, C (logicalKet 0) = ∑ w ∈ reps, α w • dpiVec w := by
  constructor
  · intro hdpe
    refine ⟨fun w => (symBasis d N).repr (C (logicalKet 0)) w, ?_⟩
    have hdisj : ∀ r₁ ∈ reps, ∀ r₂ ∈ reps, r₁ ≠ r₂ → Disjoint (orbitR r₁) (orbitR r₂) := by
      intro r₁ hr₁ r₂ hr₂ hne
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      apply hne
      have hwrel := mem_orbitR_iff.mp hw₁
      rw [permRel_iff] at hwrel
      rcases hwrel with ⟨σ, hσ, rfl⟩
      obtain ⟨_, _, hru⟩ := huniq _ (permWeight_mem_Wset_of_mem hσ (hsub r₁ hr₁))
      exact (hru r₁ ⟨hr₁, mem_orbitR_iff.mp hw₁⟩).trans
        (hru r₂ ⟨hr₂, mem_orbitR_iff.mp hw₂⟩).symm
    exact sum_orbitR_eq_of_permInvariant (C (logicalKet 0)) hdisj ((isDPI_iff C).mp hdpe).2
      fun w hw_supp => by
        obtain ⟨r, ⟨hr, hrw⟩, _⟩ := huniq w (((isDPI_iff C).mp hdpe).1 hw_supp)
        exact ⟨r, hr, hrw⟩
  · rintro ⟨α, hα⟩
    rw [isDPI_iff_opZ_and_mem_dsymSpace, hα]
    refine ⟨?_, ?_⟩
    · rw [map_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [map_smul, dpiVec_def, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun u hu => ?_
      have hurel := mem_orbitR_iff.mp hu
      rw [permRel_iff] at hurel
      rcases hurel with ⟨σ, hσ, rfl⟩
      have huW := permWeight_mem_Wset_of_mem hσ (hsub w hw)
      rw [opZ_symBasisVec, mem_Uset_iff.mp (mem_Wset_iff.mp huW).2,
        WeylHeisenberg.rootOfUnity_zero, one_smul]
    · rw [dsymSpace_def]
      exact Submodule.sum_mem _ fun w hw =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, (mem_Wset_iff.mp (hsub w hw)).1, rfl⟩)

/-! ### Section 4: `S_{d-1}` moment identities and Theorem 7 -/

private theorem dpi_sum_permWeight {d N : ℕ} [NeZero d]
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hdpe : IsDPI C)
    {σ : Equiv.Perm (ZMod d)} (hσ : σ 0 = 0) (f : WeightVec d N → ℝ) :
    ∑ u : WeightVec d N, codeWeight C u * f (permWeight σ u) =
      ∑ u : WeightVec d N, codeWeight C u * f u := by
  let e : WeightVec d N ≃ WeightVec d N :=
    { toFun := permWeight σ
      invFun := permWeight σ⁻¹
      left_inv := fun u => by rw [← permWeight_mul, mul_inv_cancel, permWeight_one]
      right_inv := fun u => by rw [← permWeight_mul, inv_mul_cancel, permWeight_one] }
  calc
    ∑ u : WeightVec d N, codeWeight C u * f (permWeight σ u)
        = ∑ u : WeightVec d N, codeWeight C (permWeight σ u) * f (permWeight σ u) :=
          Finset.sum_congr rfl fun u _ => by rw [codeWeight_permWeight hdpe hσ]
    _ = ∑ v : WeightVec d N, codeWeight C v * f v :=
          Fintype.sum_equiv e (fun u => codeWeight C (e u) * f (e u))
            (fun v => codeWeight C v * f v) fun _ => rfl

private theorem dpi_sum_swap_one {d N : ℕ} [NeZero d]
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hdpe : IsDPI C)
    {a : ZMod d} (ha : a ≠ 0) (g : ℕ → ℕ → ℝ) :
    ∑ u : WeightVec d N, codeWeight C u * g (u.1 0) (u.1 a) =
      ∑ u : WeightVec d N, codeWeight C u * g (u.1 0) (u.1 (1 : ZMod d)) := by
  have h10 : (1 : ZMod d) ≠ 0 := fun h => ha (by rw [← mul_one a, h, mul_zero])
  let σ : Equiv.Perm (ZMod d) := Equiv.swap (1 : ZMod d) a
  have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne h10.symm ha.symm
  have hσ1 : σ 1 = a := Equiv.swap_apply_left 1 a
  have hperm := dpi_sum_permWeight hdpe hσ0 (fun u => g (u.1 0) (u.1 (1 : ZMod d)))
  simpa [permWeight_apply, hσ0, hσ1] using hperm

/-- First-moment equality across nonzero indices for a DPI code. -/
theorem dpi_moment1_eq {d N : ℕ} [NeZero d]
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hdpe : IsDPI C) {a : ZMod d} (ha : a ≠ 0) :
    ∑ u : WeightVec d N, codeWeight C u * (u.1 a : ℝ) =
      ∑ u : WeightVec d N, codeWeight C u * (u.1 (1 : ZMod d) : ℝ) :=
  dpi_sum_swap_one hdpe ha (fun _ y => (y : ℝ))

/-- Diagonal second-moment equality across nonzero indices for a DPI code. -/
theorem dpi_moment2_sq_eq {d N : ℕ} [NeZero d]
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hdpe : IsDPI C) {a : ZMod d} (ha : a ≠ 0) :
    ∑ u : WeightVec d N, codeWeight C u * ((u.1 a : ℝ) ^ 2) =
      ∑ u : WeightVec d N, codeWeight C u * ((u.1 (1 : ZMod d) : ℝ) ^ 2) :=
  dpi_sum_swap_one hdpe ha (fun _ y => (y : ℝ) ^ 2)

/-- Mixed `(0, a)` second-moment equality across nonzero `a` for a DPI code. -/
theorem dpi_moment2_zero_mul_eq {d N : ℕ} [NeZero d]
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hdpe : IsDPI C) {a : ZMod d} (ha : a ≠ 0) :
    ∑ u : WeightVec d N, codeWeight C u * ((u.1 0 : ℝ) * (u.1 a : ℝ)) =
      ∑ u : WeightVec d N, codeWeight C u * ((u.1 0 : ℝ) * (u.1 (1 : ZMod d) : ℝ)) :=
  dpi_sum_swap_one hdpe ha (fun x y => (x : ℝ) * (y : ℝ))

/-- Mixed `(a, b)` second-moment equality across distinct nonzero indices for a DPI code. -/
theorem dpi_moment2_mul_eq {d N : ℕ} [NeZero d] (hd : 3 ≤ d)
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hdpe : IsDPI C)
    {a b : ZMod d} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∑ u : WeightVec d N, codeWeight C u * ((u.1 a : ℝ) * (u.1 b : ℝ)) =
      ∑ u : WeightVec d N, codeWeight C u * ((u.1 (1 : ZMod d) : ℝ) * (u.1 (2 : ZMod d) : ℝ)) := by
  have h10 : (1 : ZMod d) ≠ 0 := by
    simpa using zmod_cast_ne_of_ne_lt (a := 1) (b := 0) (by omega) (by omega) (by omega)
  have h20 : (2 : ZMod d) ≠ 0 := by
    simpa using zmod_cast_ne_of_ne_lt (a := 2) (b := 0) (by omega) (by omega) (by omega)
  have h21 : (2 : ZMod d) ≠ 1 := by
    simpa using zmod_cast_ne_of_ne_lt (a := 2) (b := 1) (by omega) (by omega) (by omega)
  let σ₁ : Equiv.Perm (ZMod d) := Equiv.swap (1 : ZMod d) a
  have hσ₁0 : σ₁ 0 = 0 := Equiv.swap_apply_of_ne_of_ne h10.symm ha.symm
  have hσ₁1 : σ₁ 1 = a := Equiv.swap_apply_left 1 a
  have hσ₁20 : σ₁ 2 ≠ 0 := fun h => h20 (σ₁.injective (h.trans hσ₁0.symm))
  have hσ₁2a : σ₁ 2 ≠ a := fun h => h21 (σ₁.injective (h.trans hσ₁1.symm))
  let σ₂ : Equiv.Perm (ZMod d) := Equiv.swap (σ₁ 2) b
  let σ : Equiv.Perm (ZMod d) := σ₁.trans σ₂
  have hσ0 : σ 0 = 0 := by
    simp [σ, hσ₁0, σ₂, Equiv.swap_apply_of_ne_of_ne hσ₁20.symm hb.symm]
  have hσ1 : σ 1 = a := by
    simp [σ, hσ₁1, σ₂, Equiv.swap_apply_of_ne_of_ne hσ₁2a.symm hab]
  have hσ2 : σ 2 = b := by simp [σ, σ₂]
  have hperm := dpi_sum_permWeight hdpe hσ0
    (fun u => (u.1 (1 : ZMod d) : ℝ) * (u.1 (2 : ZMod d) : ℝ))
  simpa [permWeight_apply, hσ1, hσ2] using hperm

/-- Under `(QF1)` and `IsDPI`, all coordinate first moments are equal. -/
theorem dpi_qf1_moment_diff_eq_zero {d N : ℕ} [NeZero d]
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (hdpe : IsDPI C)
    (hqf1 : QF1 C) (a b : ZMod d) :
    ∑ u : WeightVec d N, codeWeight C u * ((u.1 a : ℝ) - (u.1 b : ℝ)) = 0 := by
  by_cases hd1 : d = 1
  · subst hd1
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp
  · have hd2 : 2 ≤ d := by have := Nat.pos_of_ne_zero (NeZero.ne d); omega
    have hqf1' := (qf1_iff C).mp hqf1
    rw [inner_codeWord_opD hC] at hqf1'
    have hreal :
        ∑ u : WeightVec d N, codeWeight C u *
          ((u.1 (((d - 2 : ℕ) : ZMod d) - ((d - 1 : ℕ) : ZMod d)) : ℝ) -
            (u.1 (((d - 2 : ℕ) : ZMod d) + 1 - ((d - 1 : ℕ) : ZMod d)) : ℝ)) = 0 :=
      Complex.ofReal_injective (by simpa using hqf1')
    have h1 : ((d - 2 : ℕ) : ZMod d) + 1 - ((d - 1 : ℕ) : ZMod d) = 0 := by
      have : d - 2 + 1 = d - 1 := by omega
      rw [← Nat.cast_one, ← Nat.cast_add, this, sub_self]
    have hm1_ne : ((d - 2 : ℕ) : ZMod d) - ((d - 1 : ℕ) : ZMod d) ≠ 0 := by
      intro hz
      have := congrArg (· + ((d - 1 : ℕ) : ZMod d)) hz
      simp only [sub_add_cancel, zero_add] at this
      exact zmod_cast_ne_of_ne_lt (by omega : d - 2 < d) (by omega : d - 1 < d) (by omega) this
    rw [h1] at hreal
    have hM10 :
        ∑ u : WeightVec d N, codeWeight C u * (u.1 (1 : ZMod d) : ℝ) =
          ∑ u : WeightVec d N, codeWeight C u * (u.1 0 : ℝ) := by
      have hsub :
          ∑ u : WeightVec d N, codeWeight C u *
            (u.1 (((d - 2 : ℕ) : ZMod d) - ((d - 1 : ℕ) : ZMod d)) : ℝ) -
            ∑ u : WeightVec d N, codeWeight C u * (u.1 0 : ℝ) = 0 := by
        simpa [mul_sub, Finset.sum_sub_distrib] using hreal
      rw [dpi_moment1_eq hdpe hm1_ne] at hsub
      linarith
    have hval : ∀ x : ZMod d,
        ∑ u : WeightVec d N, codeWeight C u * (u.1 x : ℝ) =
          ∑ u : WeightVec d N, codeWeight C u * (u.1 0 : ℝ) := fun x => by
      by_cases hx : x = 0
      · subst hx; rfl
      · rw [dpi_moment1_eq hdpe hx, hM10]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hval a, hval b, sub_self]

/-- First part of Theorem 7 (`ms.tex:414–422`, `supplement.tex:496–525`): a DPI covariant code
satisfying `(QF1)` satisfies `(C3)`. -/
theorem dpi_condC3 {d N : ℕ} [NeZero d] {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (hC : IsQuditCode C) (hdpe : IsDPI C) (hqf1 : QF1 C) : CondC3 C := by
  rw [condC3_iff]
  refine ⟨0, fun k => ?_⟩
  rw [inner_codeWord_opD hC,
    dpi_qf1_moment_diff_eq_zero hC hdpe hqf1 (((d - 2 : ℕ) : ZMod d) - k)
      (((d - 2 : ℕ) : ZMod d) + 1 - k),
    Complex.ofReal_zero]

private noncomputable def momentM00 {d N : ℕ} [NeZero d]
    (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) : ℝ :=
  ∑ u : WeightVec d N, codeWeight C u * ((u.1 0 : ℝ) ^ 2)

private noncomputable def momentM01 {d N : ℕ} [NeZero d]
    (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) : ℝ :=
  ∑ u : WeightVec d N, codeWeight C u * ((u.1 0 : ℝ) * (u.1 (1 : ZMod d) : ℝ))

private noncomputable def momentM11 {d N : ℕ} [NeZero d]
    (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) : ℝ :=
  ∑ u : WeightVec d N, codeWeight C u * ((u.1 (1 : ZMod d) : ℝ) ^ 2)

private noncomputable def momentM12 {d N : ℕ} [NeZero d]
    (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) : ℝ :=
  ∑ u : WeightVec d N,
    codeWeight C u * ((u.1 (1 : ZMod d) : ℝ) * (u.1 (2 : ZMod d) : ℝ))

private def evalM (M00 M01 M11 M12 : ℝ) {d : ℕ} (x y : ZMod d) : ℝ :=
  if x = 0 then (if y = 0 then M00 else M01)
  else if y = 0 then M01
  else if x = y then M11
  else M12

private theorem dpi_moment2_evalM {d N : ℕ} [NeZero d] (hd : 3 ≤ d)
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hdpe : IsDPI C) (x y : ZMod d) :
    ∑ u : WeightVec d N, codeWeight C u * ((u.1 x : ℝ) * (u.1 y : ℝ)) =
      evalM (momentM00 C) (momentM01 C) (momentM11 C) (momentM12 C) x y := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · subst hx; subst hy
    simp only [evalM, ↓reduceIte, momentM00, sq]
  · subst hx
    simp only [evalM, ↓reduceIte, hy, momentM01]
    exact dpi_moment2_zero_mul_eq hdpe hy
  · subst hy
    simp only [evalM, hx, ↓reduceIte, momentM01]
    rw [← dpi_moment2_zero_mul_eq hdpe hx]
    exact Finset.sum_congr rfl fun u _ => by ring
  · by_cases hxy : x = y
    · subst hxy
      simp only [evalM, hx, ↓reduceIte, momentM11]
      simpa [sq] using dpi_moment2_sq_eq hdpe hx
    · simp only [evalM, hx, hy, hxy, ↓reduceIte, momentM12]
      exact dpi_moment2_mul_eq hd hdpe hx hy hxy

private theorem dpi_moment2_diff_evalM {d N : ℕ} [NeZero d] (hd : 3 ≤ d)
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hdpe : IsDPI C) (a b c e : ZMod d) :
    ∑ u : WeightVec d N,
      codeWeight C u * (((u.1 a : ℝ) - (u.1 b : ℝ)) * ((u.1 c : ℝ) - (u.1 e : ℝ))) =
      evalM (momentM00 C) (momentM01 C) (momentM11 C) (momentM12 C) a c -
      evalM (momentM00 C) (momentM01 C) (momentM11 C) (momentM12 C) a e -
      evalM (momentM00 C) (momentM01 C) (momentM11 C) (momentM12 C) b c +
      evalM (momentM00 C) (momentM01 C) (momentM11 C) (momentM12 C) b e := by
  have hpt : ∀ u : WeightVec d N,
      codeWeight C u * (((u.1 a : ℝ) - (u.1 b : ℝ)) * ((u.1 c : ℝ) - (u.1 e : ℝ))) =
        codeWeight C u * ((u.1 a : ℝ) * (u.1 c : ℝ)) -
        codeWeight C u * ((u.1 a : ℝ) * (u.1 e : ℝ)) -
        codeWeight C u * ((u.1 b : ℝ) * (u.1 c : ℝ)) +
        codeWeight C u * ((u.1 b : ℝ) * (u.1 e : ℝ)) := fun u => by ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, dpi_moment2_evalM hd hdpe]

private theorem evalM_self (M00 M01 M11 M12 : ℝ) {d : ℕ} (x : ZMod d) :
    evalM M00 M01 M11 M12 x x = M11 + (if x = 0 then M00 - M11 else 0) := by
  by_cases hx : x = 0 <;> simp [evalM, hx]

private theorem evalM_of_ne (M00 M01 M11 M12 : ℝ) {d : ℕ} {x y : ZMod d} (hxy : x ≠ y) :
    evalM M00 M01 M11 M12 x y =
      M12 + (if x = 0 then M01 - M12 else 0) + (if y = 0 then M01 - M12 else 0) := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    [exact absurd (hx.trans hy.symm) hxy; simp [evalM, hx, hy]; simp [evalM, hx, hy];
      simp [evalM, hx, hy, hxy]]

private theorem evalM_diag_sub (M00 M01 M11 M12 : ℝ)
    (hrel : 2 * M11 - 2 * M12 = M00 - 2 * M01 + M11) {d : ℕ} (x : ZMod d) :
    (if x = 0 then M00 - M11 else 0) - 2 * (if x = 0 then M01 - M12 else 0) = 0 := by
  by_cases hx : x = 0 <;> [ (simp only [hx, ↓reduceIte]; linarith); simp [hx] ]

private theorem evalM_case_d2 {d : ℕ} (M00 M01 M11 M12 : ℝ)
    (hrel : 2 * M11 - 2 * M12 = M00 - 2 * M01 + M11) {x y : ZMod d} (hxy : x ≠ y) :
    evalM M00 M01 M11 M12 x x - evalM M00 M01 M11 M12 x y -
      evalM M00 M01 M11 M12 y x + evalM M00 M01 M11 M12 y y = 2 * M11 - 2 * M12 := by
  rw [evalM_self, evalM_of_ne _ _ _ _ hxy, evalM_of_ne _ _ _ _ hxy.symm, evalM_self]
  linarith [evalM_diag_sub M00 M01 M11 M12 hrel x, evalM_diag_sub M00 M01 M11 M12 hrel y]

private theorem evalM_case_d3 {d : ℕ} (M00 M01 M11 M12 : ℝ)
    (hrel : 2 * M11 - 2 * M12 = M00 - 2 * M01 + M11)
    {x y z : ZMod d} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    evalM M00 M01 M11 M12 x y - evalM M00 M01 M11 M12 x z -
      evalM M00 M01 M11 M12 y y + evalM M00 M01 M11 M12 y z = M12 - M11 := by
  rw [evalM_of_ne _ _ _ _ hxy, evalM_of_ne _ _ _ _ hxz, evalM_self, evalM_of_ne _ _ _ _ hyz]
  linarith [evalM_diag_sub M00 M01 M11 M12 hrel y]

private theorem evalM_case_lt {d : ℕ} (M00 M01 M11 M12 : ℝ)
    {a b c e : ZMod d} (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) :
    evalM M00 M01 M11 M12 a c - evalM M00 M01 M11 M12 a e -
      evalM M00 M01 M11 M12 b c + evalM M00 M01 M11 M12 b e = 0 := by
  rw [evalM_of_ne _ _ _ _ hac, evalM_of_ne _ _ _ _ hae, evalM_of_ne _ _ _ _ hbc,
    evalM_of_ne _ _ _ _ hbe]
  ring

/-- Second part of Theorem 7 (`ms.tex:414–422`, `supplement.tex:528–572`): a DPI covariant code
with `3 ≤ d` satisfying `(QF2)` satisfies `(C4)` (evaluating the `ℓ = d - 3` expectation to its
true constant `M_{12} - M_{11}`). -/
theorem dpi_condC4 {d N : ℕ} [NeZero d] (hd : 3 ≤ d)
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (hdpe : IsDPI C)
    (hqf2 : QF2 C) : CondC4 C := by
  have hd2_add : ((d - 2 : ℕ) : ZMod d) + 1 = ((d - 1 : ℕ) : ZMod d) := by
    rw [show d - 1 = d - 2 + 1 by omega, Nat.cast_add, Nat.cast_one]
  have hne_sub : ∀ (k : ZMod d) {m₁ n₁ : ℕ}, m₁ < d → n₁ < d → m₁ ≠ n₁ →
      (m₁ : ZMod d) - k ≠ (n₁ : ZMod d) - k := fun k {_ _} hm hn hmn h =>
    zmod_cast_ne_of_ne_lt hm hn hmn (sub_left_inj.mp h)
  have hd2_ne0 : ((d - 2 : ℕ) : ZMod d) ≠ 0 := by
    simpa using hne_sub 0 (by omega : d - 2 < d) (by omega : 0 < d) (by omega)
  have hd1_ne0 : ((d - 1 : ℕ) : ZMod d) ≠ 0 := by
    simpa using hne_sub 0 (by omega : d - 1 < d) (by omega : 0 < d) (by omega)
  have hd2_ne_hd1 : ((d - 2 : ℕ) : ZMod d) ≠ ((d - 1 : ℕ) : ZMod d) := by
    simpa using hne_sub 0 (by omega : d - 2 < d) (by omega) (by omega)
  have hsub_ne0 : ((d - 2 : ℕ) : ZMod d) - ((d - 1 : ℕ) : ZMod d) ≠ 0 :=
    sub_ne_zero.mpr hd2_ne_hd1
  have hqf2_rel : 2 * momentM11 C - 2 * momentM12 C =
      momentM00 C - 2 * momentM01 C + momentM11 C := by
    have hqf2' := (qf2_iff C).mp hqf2
    rw [inner_opD_opD_codeWord hC, inner_opD_opD_codeWord hC] at hqf2'
    have hreal := Complex.ofReal_injective hqf2'
    simp only [sub_zero] at hreal
    rw [dpi_moment2_diff_evalM hd hdpe, dpi_moment2_diff_evalM hd hdpe, hd2_add, sub_self,
      evalM_of_ne _ _ _ _ hd2_ne_hd1, evalM_of_ne _ _ _ _ hd2_ne_hd1.symm,
      evalM_of_ne _ _ _ _ hsub_ne0, evalM_of_ne _ _ _ _ hsub_ne0.symm] at hreal
    simp only [evalM_self, hd2_ne0, hd1_ne0, hsub_ne0, ↓reduceIte] at hreal
    linarith
  rw [condC4_iff]
  intro l hl
  by_cases hl_eq : l = d - 2
  · subst hl_eq
    refine ⟨((2 * momentM11 C - 2 * momentM12 C : ℝ) : ℂ), fun k => ?_⟩
    rw [inner_opD_opD_codeWord hC, dpi_moment2_diff_evalM hd hdpe]
    congr 1
    refine evalM_case_d2 _ _ _ _ hqf2_rel ?_
    rw [hd2_add]; exact hne_sub k (by omega) (by omega) (by omega)
  · by_cases hl_eq3 : l = d - 3
    · subst hl_eq3
      refine ⟨((momentM12 C - momentM11 C : ℝ) : ℂ), fun k => ?_⟩
      rw [inner_opD_opD_codeWord hC, dpi_moment2_diff_evalM hd hdpe]
      congr 1
      have hd3_add : ((d - 3 : ℕ) : ZMod d) + 1 = ((d - 2 : ℕ) : ZMod d) := by
        rw [show d - 2 = d - 3 + 1 by omega, Nat.cast_add, Nat.cast_one]
      rw [← hd3_add]
      refine evalM_case_d3 _ _ _ _ hqf2_rel ?_ ?_ ?_
      · rw [hd3_add]; exact hne_sub k (by omega) (by omega) (by omega)
      · rw [hd3_add, hd2_add]; exact hne_sub k (by omega) (by omega) (by omega)
      · rw [hd3_add, hd2_add]; exact hne_sub k (by omega) (by omega) (by omega)
    · refine ⟨0, fun k => ?_⟩
      have hl_lt : l < d - 3 := by omega
      rw [inner_opD_opD_codeWord hC, dpi_moment2_diff_evalM hd hdpe, ← Complex.ofReal_zero]
      congr 1
      have hb_cast : (l : ZMod d) + 1 = ((l + 1 : ℕ) : ZMod d) := by simp [Nat.cast_add]
      refine evalM_case_lt _ _ _ _ (hne_sub k (by omega) (by omega) (by omega))
        (by rw [hd2_add]; exact hne_sub k (by omega) (by omega) (by omega))
        (by rw [hb_cast]; exact hne_sub k (by omega) (by omega) (by omega))
        (by rw [hb_cast, hd2_add]; exact hne_sub k (by omega) (by omega) (by omega))

/-- Theorem 7 (`ms.tex:414–422`, `supplement.tex:480–572`): a DPI covariant code with `3 ≤ d`
satisfying `(QF1)` and `(QF2)` satisfies `(C3)` and `(C4)`. -/
theorem dpi_condC3_condC4 {d N : ℕ} [NeZero d] (hd : 3 ≤ d)
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (hdpe : IsDPI C)
    (hqf1 : QF1 C) (hqf2 : QF2 C) : CondC3 C ∧ CondC4 C :=
  ⟨dpi_condC3 hC hdpe hqf1, dpi_condC4 hd hC hdpe hqf2⟩

end Papers.arxiv_2410_02407
