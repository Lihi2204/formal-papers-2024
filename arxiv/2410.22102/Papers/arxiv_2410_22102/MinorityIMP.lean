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

public import Papers.arxiv_2410_22102.MinorityDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boolean Minority: Degree-Bounded Ideal Membership Proofs in Polynomial Time (Corollary 1.2)

This module proves Corollary 1.2 (`thm:Corollary_minority`, `main.tex:98–100`) of Arpitha P.
Bharathi and Monaldo Mastrolilli, *Ideal Membership Problem for Boolean Minority and Dual
Discriminator* (`arXiv:2410.22102`), together with an unconditional non-degenerate intended-domain
witness under standard Lean axioms.

Given a Boolean constraint language `Γ` closed under the minority polymorphism, a fixed degree bound
`d : ℕ`, and an input `(C, f)` of `IMP_d(Γ)` (`f.totalDegree ≤ d`), we compute the `d`-truncated
reduced monic `degLex` Gröbner basis `G₂` via Theorem 1.1 and perform degree-by-degree `degLex`
multivariate division of `f` modulo `G₂`. Because every `g ∈ G₂` has bounded dyadic coefficients
and at most one same-degree tail monomial (with coefficient `±1`), the `ℓ₁` numerator sum at each
degree level `m ∈ {d, …, 0}` is non-increasing, preventing intermediate rational coefficient
blow-up across all `O(n^m)` same-degree elimination steps.

## Main definitions

* `Papers.arxiv_2410_22102.minorityProveMembership`: polynomial-time bounded-degree Gröbner
  membership certificate finder for `IMPd Γ d`.

## Main results

* `Papers.arxiv_2410_22102.thm_Corollary_minority` (Corollary 1.2, `thm:Corollary_minority`,
  `main.tex:98–100`): for every Boolean minority-closed language `Γ` and every fixed `d : ℕ`,
  bounded-degree ideal membership proofs (`IsGroebnerMembershipProof` and `IsMembershipProof`) for
  `IMPd Γ d` are computable in `Turing.MultiTapeTM.ComputableInPolyTime`, and
  `IMPd Γ d ∈ Cslib.Complexity.P (encIMPdInput Γ d)`.
* `Papers.arxiv_2410_22102.minority_headline_nonvacuity`: unconditional non-degenerate witness on
  the 5-variable Boolean 3-XOR language at `d = 2`.

## References

* Arpitha P. Bharathi, Monaldo Mastrolilli, *Ideal Membership Problem for Boolean Minority and Dual
  Discriminator*, `arXiv:2410.22102`, Sections 1, 2.5, 3.2.2, and Appendix A.
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial Turing.MultiTapeTM PaperLib PaperLib.MonomialOrder
open scoped _root_.MonomialOrder
section DegreeByDegreeDivision

/-- Initial denominator and scaled numerator bounds for `f = mvPolyToRaw inp.poly` in terms of
`L = (encIMPdInput Γ d inp).length`: `size ≤ (L + 2) ^ 2`. -/
private theorem init_preLevelInv {Γ : Language booleanDomain} {d : ℕ}
    (inp : IMPdInput Γ d) (G : List RawPoly) :
    let L := (encIMPdInput Γ d inp).length
    ∃ D₀ N₀ : ℕ,
      0 < D₀ ∧ 0 < N₀ ∧
      D₀ ≤ 2 ^ (L * L) ∧ N₀ ≤ 2 ^ (L * L + L) ∧
      PreLevelInv inp.inst d G inp.poly D₀ N₀ d (mvPolyToRaw inp.poly, ([], [])) := by
  intro L
  let n := inp.inst.numVars
  set rf := mvPolyToRaw inp.poly
  have hrf_wf : RawPoly.WF n rf := mvPolyToRaw_wf inp.poly
  have hrf_len : rf.length ≤ L :=
    (SizedListEncoding.length_le (encA := encPair encRawMonom encRat)
      (encL := encRawPoly) rf).trans
      (length_le_encPair_right (encInstance Γ) encRawPoly (inp.inst, rf))
  have hterm_bits : ∀ t ∈ rf, t.2.num.natAbs ≤ 2 ^ L ∧ t.2.den ≤ 2 ^ L := fun t ht ↦ by
    have hrl : (encRat t.2).length ≤ L :=
      ((length_le_encPair_right encRawMonom encRat t).trans
        (length_le_encList_of_mem (encPair encRawMonom encRat) ht)).trans
        (length_le_encPair_right (encInstance Γ) encRawPoly (inp.inst, rf))
    exact ⟨(natAbs_num_lt_two_pow_length_encRat t.2).le.trans (Nat.pow_le_pow_right (by omega) hrl),
      (den_lt_two_pow_length_encRat t.2).le.trans (Nat.pow_le_pow_right (by omega) hrl)⟩
  let D₀ : ℕ := (rf.map fun t ↦ t.2.den).prod
  have hD₀_pos : 0 < D₀ := List.prod_pos fun x hx ↦ by
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx; exact t.2.pos
  have hD₀_dvd : ∀ t ∈ rf, t.2.den ∣ D₀ := fun t ht ↦
    List.dvd_prod (List.mem_map_of_mem (f := fun s : RawMonom × ℚ ↦ s.2.den) ht)
  have hD₀_le : D₀ ≤ 2 ^ (L * L) := by
    have hprod : ∀ ls : RawPoly, (∀ t ∈ ls, t.2.den ≤ 2 ^ L) →
        (ls.map fun t ↦ t.2.den).prod ≤ (2 ^ L) ^ ls.length := by
      intro ls hls; induction ls with
      | nil => simp
      | cons t ts ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        exact Nat.mul_le_mul (hls t List.mem_cons_self)
          (ih fun s hs ↦ hls s (List.mem_cons_of_mem t hs))
    calc D₀ ≤ (2 ^ L) ^ rf.length := hprod rf fun t ht ↦ (hterm_bits t ht).2
      _ = 2 ^ (L * rf.length) := (pow_mul 2 L rf.length).symm
      _ ≤ 2 ^ (L * L) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left L hrf_len)
  let N₀ : ℕ := 2 ^ L * D₀
  have hN₀_pos : 0 < N₀ := Nat.mul_pos (by positivity) hD₀_pos
  have hN₀_le : N₀ ≤ 2 ^ (L * L + L) := by
    calc 2 ^ L * D₀ ≤ 2 ^ L * 2 ^ (L * L) := Nat.mul_le_mul_left _ hD₀_le
      _ = 2 ^ (L * L + L) := by rw [← pow_add, add_comm]
  refine ⟨D₀, N₀, hD₀_pos, hN₀_pos, hD₀_le, hN₀_le, ?_⟩
  refine ⟨hrf_wf, ⟨by simp, .nil⟩, by simp, ?_, fun t ht ↦ ?_, by simp, ⟨by simp, by simp⟩⟩
  · dsimp only [rf]; rw [rawToMvPoly_mvPolyToRaw, rawToMvPoly_nil]; simp
  · have htwf := (hrf_wf.1 t ht).1
    have htc : inp.poly.coeff (rawToMonom n t.1) = t.2 := by
      simpa [rf, rawToMvPoly_mvPolyToRaw] using coeff_find_of_wf hrf_wf ht
    have hsupp : rawToMonom n t.1 ∈ inp.poly.support :=
      mem_support_iff.2 (htc ▸ (hrf_wf.1 t ht).2)
    have hdeg_t : t.1.length ≤ d := by
      rw [← degree_rawToMonom htwf]
      exact (Finset.le_sup (f := fun s ↦ s.sum fun _ e ↦ e) hsupp).trans inp.totalDegree_le
    have hdvd : t.2.den ∣ levelDen d D₀ (d - d) := by
      simpa [levelDen_eq_pow_mul] using hD₀_dvd t ht
    have hnum : (t.2 * ((levelDen d D₀ (d - d) : ℕ) : ℚ)).num.natAbs ≤
        levelNum d n N₀ (d - d) := by
      simp only [Nat.sub_self, levelDen_eq_pow_mul, pow_zero, one_mul, levelNum_eq_pow_mul]
      obtain ⟨k, hk⟩ := hD₀_dvd t ht
      have hk_le : k ≤ D₀ := hk ▸ Nat.le_mul_of_pos_left k t.2.pos
      have hqd : (t.2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 t.2.pos.ne'
      have heq : t.2 * (D₀ : ℚ) = ((t.2.num * (k : ℤ) : ℤ) : ℚ) := by
        calc t.2 * (D₀ : ℚ) = (t.2.num : ℚ) / (t.2.den : ℚ) * ((t.2.den * k : ℕ) : ℚ) := by
              rw [Rat.num_div_den t.2, hk]
          _ = (t.2.num : ℚ) * ((t.2.den : ℚ)⁻¹ * (t.2.den : ℚ)) * (k : ℚ) := by
              push_cast; ring
          _ = ((t.2.num * (k : ℤ) : ℤ) : ℚ) := by
              rw [inv_mul_cancel₀ hqd, mul_one]; push_cast; rfl
      rw [heq, Rat.num_intCast, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (hterm_bits t ht).1 hk_le
    exact ⟨hdeg_t, hdvd, hnum, _root_.MonomialOrder.degLex.le_degree hsupp⟩

/-- Polynomial size upper bound on `Rden.size` and `Rnum.size` in
`L = (encIMPdInput Γ d inp).length` for fixed `d`. -/
private theorem rden_rnum_size_bound (d n L D₀ N₀ : ℕ) (hn : n ≤ L)
    (hD₀ : D₀ ≤ 2 ^ (L * L)) (hN₀ : N₀ ≤ 2 ^ (L * L + L)) :
    (levelDen d D₀ (d + 1)).size ≤ d * (d + 1) + L * L + 1 ∧
      ((n + 1) ^ d * levelNum d n N₀ (d + 1)).size ≤
        (d + 1) * (2 * d + (2 ^ d * puNumBound d + 1).size + 2 * d * (L + 1)) +
          d * (L + 1) + L * L + L + 2 := by
  have hd_lt : levelDen d D₀ (d + 1) < 2 ^ (d * (d + 1) + L * L + 1) := by
    rw [levelDen_eq_pow_mul, ← pow_mul]
    calc 2 ^ (d * (d + 1)) * D₀ ≤ 2 ^ (d * (d + 1)) * 2 ^ (L * L) :=
          Nat.mul_le_mul_left _ hD₀
      _ = 2 ^ (d * (d + 1) + L * L) := (pow_add _ _ _).symm
      _ < 2 ^ (d * (d + 1) + L * L + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  refine ⟨Nat.size_le.2 hd_lt, Nat.size_le.2 ?_⟩
  have hn_pow : n + 1 ≤ 2 ^ (L + 1) :=
    (Nat.add_le_add_right hn 1).trans Nat.lt_two_pow_self.le
  set K := 2 ^ d * puNumBound d + 1
  have hK_le : K ≤ 2 ^ K.size := (Nat.lt_size_self K).le
  have hfac : 2 ^ d * K * (n + 1) ^ (2 * d) ≤
      2 ^ (2 * d + K.size + 2 * d * (L + 1)) := by
    have hp : (n + 1) ^ (2 * d) ≤ 2 ^ (2 * d * (L + 1)) := by
      calc (n + 1) ^ (2 * d) ≤ (2 ^ (L + 1)) ^ (2 * d) := Nat.pow_le_pow_left hn_pow _
        _ = 2 ^ (2 * d * (L + 1)) := by rw [← pow_mul, mul_comm]
    have hd2 : 2 ^ d ≤ 2 ^ (2 * d) := Nat.pow_le_pow_right (by omega) (by omega)
    calc 2 ^ d * K * (n + 1) ^ (2 * d)
        ≤ 2 ^ (2 * d) * 2 ^ K.size * 2 ^ (2 * d * (L + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hd2 hK_le) hp
      _ = 2 ^ (2 * d + K.size + 2 * d * (L + 1)) := by rw [← pow_add, ← pow_add]
  have hnd : (n + 1) ^ d ≤ 2 ^ (d * (L + 1)) := by
    calc (n + 1) ^ d ≤ (2 ^ (L + 1)) ^ d := Nat.pow_le_pow_left hn_pow d
      _ = 2 ^ (d * (L + 1)) := by rw [← pow_mul, mul_comm]
  set E1 := 2 * d + K.size + 2 * d * (L + 1)
  have hlnum : levelNum d n N₀ (d + 1) ≤ 2 ^ ((d + 1) * E1 + (L * L + L)) := by
    rw [levelNum_eq_pow_mul]
    calc (2 ^ d * K * (n + 1) ^ (2 * d)) ^ (d + 1) * N₀
        ≤ (2 ^ E1) ^ (d + 1) * 2 ^ (L * L + L) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hfac (d + 1)) hN₀
      _ = 2 ^ ((d + 1) * E1 + (L * L + L)) := by rw [← pow_mul, mul_comm E1, ← pow_add]
  calc (n + 1) ^ d * levelNum d n N₀ (d + 1)
      ≤ 2 ^ (d * (L + 1)) * 2 ^ ((d + 1) * E1 + (L * L + L)) := Nat.mul_le_mul hnd hlnum
    _ = 2 ^ ((d + 1) * E1 + d * (L + 1) + L * L + L) := by
        rw [← pow_add]; congr 1; ring
    _ < 2 ^ ((d + 1) * E1 + d * (L + 1) + L * L + L + 2) :=
        Nat.pow_lt_pow_right (by omega) (by omega)

/-- Exact algebraic soundness and completeness of `minorityProveMembership hΓ d`. -/
theorem minorityProveMembership_spec {Γ : Language booleanDomain} (hΓ : Γ.IsMinorityClosed)
    (d : ℕ) (inp : IMPdInput Γ d) :
    (inp ∈ IMPd Γ d →
      ∃ cert, minorityProveMembership hΓ d inp = some cert ∧
        IsGroebnerMembershipProof inp.inst (minorityTruncatedGB hΓ d inp.inst) inp.poly cert ∧
        IsMembershipProof inp.inst inp.poly cert) ∧
    (inp ∉ IMPd Γ d → minorityProveMembership hΓ d inp = none) ∧
    (∀ cert, minorityProveMembership hΓ d inp = some cert →
      IsGroebnerMembershipProof inp.inst (minorityTruncatedGB hΓ d inp.inst) inp.poly cert) := by
  let C := inp.inst
  let n := C.numVars
  let f := inp.poly
  set rf := mvPolyToRaw f
  set templates := minorityRawTemplates hΓ
  set G := minorityRawGB templates d (instanceToRaw Γ C)
  let Gset : Set (MvPolynomial (Fin n) ℚ) := (minorityTruncatedGB hΓ d C : Set _)
  have hrf_wf : RawPoly.WF n rf := mvPolyToRaw_wf f
  have hGB := minorityTruncatedGB_isTruncatedReducedGroebnerBasis hΓ d C
  have hcore :
      (∃ cert, minorityProveMembership hΓ d inp = some cert ∧
        IsGroebnerMembershipProof C Gset f cert) ∨
      (minorityProveMembership hΓ d inp = none ∧ f ∉ C.combinatorialIdeal) := by
    by_cases hfe : rf.isEmpty = true
    · have hrf_nil : rf = [] := List.isEmpty_iff.1 hfe
      have hf0 : f = 0 := by
        rw [← rawToMvPoly_mvPolyToRaw f]
        exact (rawToMvPoly_eq_zero_iff hrf_wf).2 hrf_nil
      left
      refine ⟨[], ?_, ⟨⟨by simp [hf0], by simp⟩, by simp⟩⟩
      change Option.map (rawToCert n) (minorityProveRaw d n G rf) = some []
      simp [minorityProveRaw_eq_ite, hfe, rawToCert_nil]
    · have hf_ne : f ≠ 0 := fun h0 ↦ hfe (List.isEmpty_iff.2
        ((rawToMvPoly_eq_zero_iff hrf_wf).1 (by simpa [rf, rawToMvPoly_mvPolyToRaw] using h0)))
      have hfe_f : rf.isEmpty = false := Bool.eq_false_iff.2 hfe
      by_cases hG1 : G = [[([], 1)]]
      · left
        have h1_wf : RawPoly.WF n [([], 1)] :=
          ⟨fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact ⟨RawMonom.wf_nil n, one_ne_zero⟩,
            List.pairwise_singleton _ _⟩
        have h1_mv : rawToMvPoly n [([], 1)] = 1 := rawToMvPoly_const_one n
        have h1_mem : (1 : MvPolynomial (Fin n) ℚ) ∈ Gset := by
          change (1 : MvPolynomial (Fin n) ℚ) ∈ ((G.map (rawToMvPoly n)).toFinset : Set _)
          simp [hG1, h1_mv]
        have h1_ideal : (1 : MvPolynomial (Fin n) ℚ) ∈ C.combinatorialIdeal :=
          (isTruncatedReducedGroebnerBasis_degLex_iff.1 hGB).1 h1_mem
        refine ⟨[(f, 1)], ?_, ?_⟩
        · change Option.map (rawToCert n) (minorityProveRaw d n G rf) = some [(f, 1)]
          simp [minorityProveRaw_eq_ite, hfe_f, hG1, rawToCert_eq_map, rf,
            rawToMvPoly_mvPolyToRaw, h1_mv]
        · refine ⟨⟨by simp, fun p hp ↦ ?_⟩, fun p hp ↦ ?_⟩
          · rw [List.mem_singleton.1 hp]
            exact ⟨h1_ideal, by simp, fun _ _ ↦ by simp⟩
          · rw [List.mem_singleton.1 hp]
            exact ⟨h1_mem, fun _ _ ↦ by simp⟩
      · -- Satisfiable case: `gf2RREFPivots = some pivots` and `IsMinorityBasisPoly`!
        have hpiv_ex : ∃ pivots, gf2RREFPivots n
            (compileMinorityEqs templates (instanceToRaw Γ C)) = some pivots := by
          cases heq : gf2RREFPivots n (compileMinorityEqs templates (instanceToRaw Γ C)) with
          | none =>
            exfalso; apply hG1
            dsimp only [G]
            rw [minorityRawGB_eq_fromMonoms, minorityRawGBFromMonoms_eq_match]
            have hri1 : (instanceToRaw Γ C).1 = n := rfl
            rw [hri1, heq]
          | some ps => exact ⟨ps, rfl⟩
        obtain ⟨pivots, heq_piv⟩ := hpiv_ex
        obtain ⟨B, _, _, _, _, _, hB_mem, hG2, _, _, _, _⟩ :=
          runAlg1_prefix_invariant C heq_piv d _ (List.prefix_refl _)
        have hB_deg : ∀ b ∈ B, b.length ≤ d := fun b hb ↦ by
          rcases hB_mem b hb with rfl | hbm
          · simp
          · exact (((enumMonomsPosUpTo_spec n d).1 b).1 hbm).2.2
        have hG_basis : ∀ g ∈ G, IsMinorityBasisPoly C d B g := fun g hg ↦ by
          have hG_eq : G = canonRawBasis
              (runAlg1OnMonoms n (pivotsToVarExpr n pivots) (enumMonomsPosUpTo n d)).1 := by
            dsimp only [G]
            rw [minorityRawGB_eq_fromMonoms, minorityRawGBFromMonoms_eq_match]
            have hri1 : (instanceToRaw Γ C).1 = n := rfl
            rw [hri1, heq_piv]
          rw [hG_eq, mem_canonRawBasis_iff] at hg
          exact (hG2 g hg).1
        obtain ⟨D₀, N₀, hD₀, hN₀, _, _, hinit⟩ := init_preLevelInv inp G
        have hdown : ∀ (m : ℕ), m ≤ d → ∀ st, PreLevelInv C d G f D₀ N₀ m st →
            let fin := divDownFrom G n m st
            fin.1 = [] ∧ RawPoly.WF n fin.2.1 ∧
            (∀ pr ∈ fin.2.2, RawPoly.WF n pr.1 ∧ RawPoly.WF n pr.2 ∧ pr.2 ∈ G) ∧
            (f = rawToMvPoly n fin.2.1 +
              (fin.2.2.map fun pr ↦ rawToMvPoly n pr.1 * rawToMvPoly n pr.2).sum) ∧
            (∀ t ∈ fin.2.1, t.1.length ≤ d ∧
              ∀ g ∈ G, ¬ rawToMonom n (g.headD ([], 0)).1 ≤ rawToMonom n t.1) ∧
            (∀ pr ∈ fin.2.2,
              let h := rawToMvPoly n pr.1
              let g := rawToMvPoly n pr.2
              g ∈ C.combinatorialIdeal ∧
              (h * g).totalDegree ≤ f.totalDegree ∧
              (h ≠ 0 → g ≠ 0 → h.totalDegree + g.totalDegree ≤ f.totalDegree ∧
                _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree g) +
                  _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree h) ≤
                  _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f))) := by
          intro m; induction m with
          | zero =>
            intro hm st hst
            exact (divLevel_spec hG_basis hB_deg hf_ne hD₀ hN₀ hm hst).2.2 rfl
          | succ m ih =>
            intro hm st hst
            have hstep := (divLevel_spec hG_basis hB_deg hf_ne hD₀ hN₀ hm hst).2.1 m rfl
            exact ih (Nat.le_of_succ_le hm) _ hstep
        set fin := divDownFrom G n d (rf, ([], []))
        obtain ⟨_, hrem_wf, hcert_wf, hdecomp, hrem_irr, hcert_sp⟩ := hdown d le_rfl _ hinit
        have hmp_eq : minorityProveMembership hΓ d inp =
            Option.map (rawToCert n)
              (if fin.2.1.isEmpty then some fin.2.2 else none) := by
          change Option.map (rawToCert n) (minorityProveRaw d n G rf) = _
          simp [minorityProveRaw_eq_ite, hfe_f, hG1, fin]
        rw [hmp_eq]
        by_cases hre : fin.2.1.isEmpty = true
        · left
          have hrem_nil : fin.2.1 = [] := List.isEmpty_iff.1 hre
          refine ⟨rawToCert n fin.2.2, by rw [hre]; rfl,
            ⟨⟨?_, ?_⟩, ?_⟩⟩
          · have hdecomp' : f = rawToMvPoly n fin.2.1 +
                (fin.2.2.map fun pr ↦ rawToMvPoly n pr.1 * rawToMvPoly n pr.2).sum := hdecomp
            rw [hdecomp', hrem_nil]
            have h0p : rawToMvPoly n [] = 0 := rawToMvPoly_nil n
            rw [h0p, zero_add, rawToCert_eq_map, List.map_map]; rfl
          · intro p hp
            obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hp
            obtain ⟨hgi, htd, hsum⟩ := hcert_sp pr hpr
            exact ⟨hgi, htd, fun h1 h2 ↦ (hsum h1 h2).1⟩
          · intro p hp
            obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hp
            have hgm : rawToMvPoly n pr.2 ∈ Gset :=
              List.mem_toFinset.2 (List.mem_map_of_mem (hcert_wf pr hpr).2.2)
            exact ⟨hgm, fun h1 h2 ↦ (hcert_sp pr hpr).2.2 h1 h2 |>.2⟩
        · right
          have hre_f : fin.2.1.isEmpty = false := Bool.eq_false_iff.2 hre
          refine ⟨by simp [fin, hre_f], fun hf_mem ↦ ?_⟩
          set r := rawToMvPoly n fin.2.1
          have hr_ne : r ≠ 0 := fun hr0 ↦
            hre (List.isEmpty_iff.2 ((rawToMvPoly_eq_zero_iff hrem_wf).1 hr0))
          have hsum_aux : ∀ ls : RawCert,
              (∀ pr ∈ ls, rawToMvPoly n pr.2 ∈ C.combinatorialIdeal) →
              (ls.map fun pr ↦ rawToMvPoly n pr.1 * rawToMvPoly n pr.2).sum ∈
                C.combinatorialIdeal := by
            intro ls hls; induction ls with
            | nil => simp
            | cons pr prs ih =>
              rw [List.map_cons, List.sum_cons]
              exact C.combinatorialIdeal.add_mem
                (C.combinatorialIdeal.mul_mem_left _ (hls pr List.mem_cons_self))
                (ih fun q hq ↦ hls q (List.mem_cons_of_mem pr hq))
          have hsum_mem := hsum_aux fin.2.2 fun pr hpr ↦ (hcert_sp pr hpr).1
          have hr_mem : r ∈ C.combinatorialIdeal := by
            have : r = f - (fin.2.2.map fun pr ↦
                rawToMvPoly n pr.1 * rawToMvPoly n pr.2).sum := by rw [hdecomp]; ring
            rw [this]
            exact C.combinatorialIdeal.sub_mem hf_mem hsum_mem
          have hr_deg : r.totalDegree ≤ d := by
            rw [totalDegree]
            refine Finset.sup_le fun α hα ↦ ?_
            have ht := mem_of_coeff_ne_zero_of_wf hrem_wf (mem_support_iff.1 hα)
            have hsum_len : (α.sum fun _ e ↦ e) = (monomToRaw α).length := by
              conv_lhs => rw [← rawToMonom_monomToRaw α]
              exact degree_rawToMonom (monomToRaw_wf α)
            rw [hsum_len]
            exact (hrem_irr _ ht).1
          obtain ⟨g, hgG, hgle⟩ :=
            (isTruncatedReducedGroebnerBasis_degLex_iff.1 hGB).2.2.2.2.2 _ hr_mem hr_ne hr_deg
          obtain ⟨gr, hgr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hgG)
          obtain ⟨hgr_wf, q, tail, rfl, _, _, _, _, _, _⟩ := hG_basis gr hgr
          rw [(rawToMvPoly_cons_leading hgr_wf).2.1] at hgle
          have ht := mem_of_coeff_ne_zero_of_wf hrem_wf
            (mem_support_iff.1 (_root_.MonomialOrder.degLex.degree_mem_support hr_ne))
          exact (hrem_irr _ ht).2 ((q, 1) :: tail) hgr
            (by simpa [rawToMonom_monomToRaw] using hgle)
  rcases hcore with ⟨cert, heq, hgr⟩ | ⟨hnone, hnot⟩
  · refine ⟨fun _ ↦ ⟨cert, heq, hgr, hgr.1⟩,
      fun hn ↦ absurd (mem_impd_iff.2 hgr.1.mem_combinatorialIdeal) hn,
      fun c hc ↦ by rw [heq] at hc; cases hc; exact hgr⟩
  · exact ⟨fun hm ↦ absurd (mem_impd_iff.1 hm) hnot,
      fun _ ↦ hnone, fun c hc ↦ by rw [hnone] at hc; cases hc⟩

private theorem polytime_minorityRawGB_inp {Γ : Language booleanDomain} (hΓ : Γ.IsMinorityClosed)
    (d : ℕ) :
    ComputableInPolyTime
      (fun inp : IMPdInput Γ d ↦
        minorityRawGB (minorityRawTemplates hΓ) d (instanceToRaw Γ inp.inst))
      (encIMPdInput Γ d) (encList encRawPoly) := by
  have hpair_in : ComputableInPolyTime
      (fun inp : IMPdInput Γ d ↦ (inp.inst, mvPolyToRaw inp.poly))
      (encIMPdInput Γ d) (encPair (encInstance Γ) encRawPoly) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hbasis := ((thm_MainTheorem hΓ).choose_spec d).2.1.comp hpair_in.fst'
  have hpair_eq : ∀ C : Instance Γ,
      encBasisOut ⟨C.numVars, minorityTruncatedGB hΓ d C⟩ =
        encPair encUnary (encList encRawPoly)
          (C.numVars, minorityRawGB (minorityRawTemplates hΓ) d (instanceToRaw Γ C)) := by
    intro C
    simp only [encBasisOut_apply, encSigma_apply, encPair_apply, minorityTruncatedGB_eq_toFinset,
      minorityRawGB_eq_fromMonoms, minorityRawGBFromMonoms_eq_match]
    congr 1
    have hri1 : (instanceToRaw Γ C).1 = C.numVars := rfl
    cases heq : gf2RREFPivots (instanceToRaw Γ C).1
        (compileMinorityEqs (minorityRawTemplates hΓ) (instanceToRaw Γ C)) with
    | none =>
      have hwf1 : ∀ g ∈ ([[([], 1)]] : List RawPoly), RawPoly.WF C.numVars g := fun g hg ↦ by
        rw [List.mem_singleton.1 hg]
        exact ⟨fun t ht ↦ by
          rw [List.mem_singleton.1 ht]; exact ⟨RawMonom.wf_nil C.numVars, one_ne_zero⟩,
          List.pairwise_singleton _ _⟩
      rw [encPolyBasis_of_wf hwf1]; rfl
    | some ps =>
      rw [hri1] at heq
      obtain ⟨_, _, _, _, _, _, _, hG2, _, _, _, _⟩ :=
        runAlg1_prefix_invariant C heq d _ (List.prefix_refl _)
      set G2 := (runAlg1OnMonoms C.numVars (pivotsToVarExpr C.numVars ps)
        (enumMonomsPosUpTo C.numVars d)).1
      have hset : ((canonRawBasis G2).map (rawToMvPoly C.numVars)).toFinset =
          (G2.map (rawToMvPoly C.numVars)).toFinset := by
        ext p; simp [mem_canonRawBasis_iff]
      rw [hri1, hset, encPolyBasis_of_wf (fun g hg ↦ (hG2 g hg).1.wf)]
  have hpair : ComputableInPolyTime
      (fun inp : IMPdInput Γ d ↦ (inp.inst.numVars,
        minorityRawGB (minorityRawTemplates hΓ) d (instanceToRaw Γ inp.inst)))
      (encIMPdInput Γ d) (encPair encUnary (encList encRawPoly)) :=
    hbasis.of_enc_eq fun inp ↦ (hpair_eq inp.inst).symm
  exact hpair.snd'

private noncomputable def minorityBdiv {Γ : Language booleanDomain}
    (hΓ : Γ.IsMinorityClosed) (d : ℕ) (inp : IMPdInput Γ d) : ℕ :=
  let Ksz : ℕ := (2 ^ d * puNumBound d + 1).size
  let L := (encIMPdInput Γ d inp).length
  let gLen := (encList encRawPoly
    (minorityRawGB (minorityRawTemplates hΓ) d (instanceToRaw Γ inp.inst))).length
  let szB := (d + 2) * (4 * d + Ksz + 4) * (L + 1) ^ 2 + 16
  let pEnc := ((d + 1) * (L + 1) ^ d) * (12 * d * (L + 1) + 6 * szB + 16)
  let cEnc :=
    ((d + 1) * (L + 1) ^ d) * (4 * (12 * d * (L + 1) + 6 * szB + 16) + 2 * gLen + 16)
  4 * gLen + 16 * pEnc + 8 * cEnc + 64

private theorem minorityEncState_le {Γ : Language booleanDomain} (hΓ : Γ.IsMinorityClosed)
    (d : ℕ) (inp : IMPdInput Γ d) {D₀ N₀ : ℕ}
    (hD₀ : D₀ ≤ 2 ^ ((encIMPdInput Γ d inp).length * (encIMPdInput Γ d inp).length))
    (hN₀ : N₀ ≤ 2 ^ ((encIMPdInput Γ d inp).length * (encIMPdInput Γ d inp).length +
      (encIMPdInput Γ d inp).length))
    (sti : DivState) :
    let n := inp.inst.numVars
    let G := minorityRawGB (minorityRawTemplates hΓ) d (instanceToRaw Γ inp.inst)
    let Rden := levelDen d D₀ (d + 1)
    let Rnum := (n + 1) ^ d * levelNum d n N₀ (d + 1)
    RawPoly.WF n sti.1 → RawPoly.WF n sti.2.1 →
    (∀ t ∈ sti.1, t.1.length ≤ d ∧ t.2.num.natAbs ≤ Rnum ∧ t.2.den ≤ Rden) →
    (∀ t ∈ sti.2.1, t.1.length ≤ d ∧ t.2.num.natAbs ≤ Rnum ∧ t.2.den ≤ Rden) →
    sti.2.2.length ≤ (d + 1) * (n + 1) ^ d →
    (∀ pr ∈ sti.2.2, RawPoly.WF n pr.1 ∧ pr.1.length ≤ 1 ∧ pr.2 ∈ G ∧
      ∀ t ∈ pr.1, t.1.length ≤ d ∧ t.2.num.natAbs ≤ Rnum ∧ t.2.den ≤ Rden) →
    (encPair (encList encRawPoly) encDivState (G, sti)).length ≤ minorityBdiv hΓ d inp := by
  intro n G Rden Rnum hw1 hw2 ht1 ht2 hcl hct
  let Ksz : ℕ := (2 ^ d * puNumBound d + 1).size
  set L := (encIMPdInput Γ d inp).length
  set gLen := (encList encRawPoly G).length
  have hn_le : n ≤ L :=
    ((length_encInstance_poly_numVars Γ).1 inp.inst).trans
      (length_le_encPair_left (encInstance Γ) encRawPoly (inp.inst, mvPolyToRaw inp.poly))
  obtain ⟨hsd, hsn⟩ := rden_rnum_size_bound d n L D₀ N₀ hn_le hD₀ hN₀
  set szB := (d + 2) * (4 * d + Ksz + 4) * (L + 1) ^ 2 + 16
  have hsd_le : Rden.size ≤ szB := hsd.trans (by
    dsimp only [szB, Ksz]
    have hK1 : 0 ≤ (2 ^ d * puNumBound d + 1).size * (L + 1) ^ 2 := Nat.zero_le _
    have hK2 : 0 ≤ d * (2 ^ d * puNumBound d + 1).size * (L + 1) ^ 2 := Nat.zero_le _
    have hd2 : 0 ≤ d ^ 2 * L ^ 2 := Nat.zero_le _
    have hd1 : 0 ≤ d * L ^ 2 := Nat.zero_le _
    nlinarith [sq_nonneg L, sq_nonneg d])
  have hsn_le : Rnum.size ≤ szB := hsn.trans (by
    dsimp only [szB, Ksz]
    have hK1 : 0 ≤ (2 ^ d * puNumBound d + 1).size * L := Nat.zero_le _
    have hK2 : 0 ≤ (2 ^ d * puNumBound d + 1).size * L ^ 2 := Nat.zero_le _
    have hK3 : 0 ≤ d * (2 ^ d * puNumBound d + 1).size * L := Nat.zero_le _
    have hK4 : 0 ≤ d * (2 ^ d * puNumBound d + 1).size * L ^ 2 := Nat.zero_le _
    have hd1 : 0 ≤ d * L ^ 2 := Nat.zero_le _
    have hd2 : 0 ≤ d ^ 2 * L ^ 2 := Nat.zero_le _
    nlinarith [sq_nonneg L, sq_nonneg d])
  set unitB := 12 * d * (L + 1) + 6 * szB + 16
  have hunit : 4 * d * (2 * n + 1) + 4 * Rnum.size + 2 * Rden.size + 10 ≤ unitB := by
    dsimp only [unitB]; nlinarith [Nat.zero_le (d * n), Nat.zero_le (d * L)]
  have hcnt_le : (d + 1) * (n + 1) ^ d ≤ (d + 1) * (L + 1) ^ d :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hn_le 1) d)
  have hp1 : (encRawPoly sti.1).length ≤ ((d + 1) * (L + 1) ^ d) * unitB :=
    (length_encRawPoly_of_bounds
      ((length_le_enumUpTo_of_wf hw1 fun t ht ↦ (ht1 t ht).1).trans hcnt_le)
      fun t ht ↦ ⟨(hw1.1 t ht).1, (ht1 t ht).1, (ht1 t ht).2.1, (ht1 t ht).2.2⟩).trans
      (Nat.mul_le_mul_left _ hunit)
  have hp2 : (encRawPoly sti.2.1).length ≤ ((d + 1) * (L + 1) ^ d) * unitB :=
    (length_encRawPoly_of_bounds
      ((length_le_enumUpTo_of_wf hw2 fun t ht ↦ (ht2 t ht).1).trans hcnt_le)
      fun t ht ↦ ⟨(hw2.1 t ht).1, (ht2 t ht).1, (ht2 t ht).2.1, (ht2 t ht).2.2⟩).trans
      (Nat.mul_le_mul_left _ hunit)
  have hcert_enc : (encRawCert sti.2.2).length ≤
      ((d + 1) * (L + 1) ^ d) * (4 * unitB + 2 * gLen + 16) := by
    have hb := length_encList_le (encPair encRawPoly encRawPoly) sti.2.2
      (b := 2 * unitB + gLen + 1) fun pr hpr ↦ by
        obtain ⟨hw, hl, hg, ht⟩ := hct pr hpr
        have h1 : (encRawPoly pr.1).length ≤ unitB := by
          have h1' := length_encRawPoly_of_bounds hl fun t htm ↦
            ⟨(hw.1 t htm).1, (ht t htm).1, (ht t htm).2.1, (ht t htm).2.2⟩
          simpa only [one_mul] using h1'.trans (Nat.mul_le_mul_left 1 hunit)
        have h2 : (encRawPoly pr.2).length ≤ gLen :=
          length_le_encList_of_mem encRawPoly hg
        rw [length_encPair]; omega
    exact hb.trans (Nat.mul_le_mul (hcl.trans hcnt_le) (by omega))
  have hlhs : (encPair (encList encRawPoly) encDivState (G, sti)).length =
      2 * gLen + 1 + (2 * (encRawPoly sti.1).length + 1 +
        (2 * (encRawPoly sti.2.1).length + 1 + (encRawCert sti.2.2).length)) := by
    simp [gLen]
  have hrhs : minorityBdiv hΓ d inp =
      4 * gLen + 16 * (((d + 1) * (L + 1) ^ d) * unitB) +
        8 * (((d + 1) * (L + 1) ^ d) * (4 * unitB + 2 * gLen + 16)) + 64 := rfl
  rw [hlhs, hrhs]
  linarith [hp1, hp2, hcert_enc]

private theorem minorityActive_basis {Γ : Language booleanDomain} (hΓ : Γ.IsMinorityClosed)
    (d : ℕ) (inp : IMPdInput Γ d)
    (hG_ne : minorityRawGB (minorityRawTemplates hΓ) d (instanceToRaw Γ inp.inst) ≠ [[([], 1)]]) :
    ∃ B : List RawMonom, (∀ b ∈ B, b.length ≤ d) ∧
      ∀ g ∈ minorityRawGB (minorityRawTemplates hΓ) d (instanceToRaw Γ inp.inst),
        IsMinorityBasisPoly inp.inst d B g := by
  have hpiv_ex : ∃ ps, gf2RREFPivots inp.inst.numVars
      (compileMinorityEqs (minorityRawTemplates hΓ) (instanceToRaw Γ inp.inst)) = some ps := by
    cases heq : gf2RREFPivots inp.inst.numVars
        (compileMinorityEqs (minorityRawTemplates hΓ) (instanceToRaw Γ inp.inst)) with
    | none =>
      exfalso; apply hG_ne
      rw [minorityRawGB_eq_fromMonoms, minorityRawGBFromMonoms_eq_match]
      have hri1 : (instanceToRaw Γ inp.inst).1 = inp.inst.numVars := rfl
      rw [hri1, heq]
    | some ps => exact ⟨ps, rfl⟩
  obtain ⟨ps, heq_ps⟩ := hpiv_ex
  obtain ⟨B, _, _, _, _, _, hBm, hG2, _, _, _, _⟩ :=
    runAlg1_prefix_invariant inp.inst heq_ps d _ (List.prefix_refl _)
  refine ⟨B, fun b hb ↦ ?_, fun g hg ↦ ?_⟩
  · rcases hBm b hb with rfl | h
    · simp
    · exact (((enumMonomsPosUpTo_spec inp.inst.numVars d).1 b).1 h).2.2
  · have hG_eq : minorityRawGB (minorityRawTemplates hΓ) d (instanceToRaw Γ inp.inst) =
        canonRawBasis (runAlg1OnMonoms inp.inst.numVars
          (pivotsToVarExpr inp.inst.numVars ps) (enumMonomsPosUpTo inp.inst.numVars d)).1 := by
      rw [minorityRawGB_eq_fromMonoms, minorityRawGBFromMonoms_eq_match]
      have hri1 : (instanceToRaw Γ inp.inst).1 = inp.inst.numVars := rfl
      rw [hri1, heq_ps]
    rw [hG_eq, mem_canonRawBasis_iff] at hg
    exact (hG2 g hg).1

/-- Polynomial-time computability of `minorityProveMembership hΓ d` on `IMPdInput Γ d`. -/
theorem polytime_minorityProveMembership {Γ : Language booleanDomain} (hΓ : Γ.IsMinorityClosed)
    (d : ℕ) :
    ComputableInPolyTime
      (fun inp : IMPdInput Γ d ↦ (⟨inp.inst.numVars, minorityProveMembership hΓ d inp⟩ :
        Σ n, Option (List (MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ))))
      (encIMPdInput Γ d) encCertOut := by
  let encIn := encIMPdInput Γ d
  let encS := encPair (encList encRawPoly) encDivState
  have hpair_in : ComputableInPolyTime
      (fun inp : IMPdInput Γ d ↦ (inp.inst, mvPolyToRaw inp.poly))
      encIn (encPair (encInstance Γ) encRawPoly) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hrf := hpair_in.snd'
  have hn : ComputableInPolyTime (fun inp : IMPdInput Γ d ↦ inp.inst.numVars) encIn encUnary :=
    (polytime_instanceToRaw Γ).fst'.comp hpair_in.fst'
  have hG := polytime_minorityRawGB_inp hΓ d
  let Gfn : IMPdInput Γ d → List RawPoly :=
    fun inp ↦ minorityRawGB (minorityRawTemplates hΓ) d (instanceToRaw Γ inp.inst)
  have hG_poly : PolyBounded (fun inp : IMPdInput Γ d ↦ (encIn inp).length)
      (fun inp ↦ (encList encRawPoly (Gfn inp)).length) := hG.polyBounded_length
  let active : IMPdInput Γ d → Bool := fun inp ↦
    !(mvPolyToRaw inp.poly).isEmpty && !decide (Gfn inp = [[([], 1)]])
  have hact_poly : ComputableInPolyTime active encIn encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_not.comp
        ((ComputableInPolyTime.listIsEmpty' (encPair encRawMonom encRat)).comp hrf))
      (ComputableInPolyTime.bool_not.comp
        (hG.decide_eq' (ComputableInPolyTime.const (encOut := encList encRawPoly)
          ([[([], 1)]] : List RawPoly))))
  have hBdiv_pb : PolyBounded (fun inp : IMPdInput Γ d ↦ (encIn inp).length)
      (minorityBdiv hΓ d) := by
    let Ksz : ℕ := (2 ^ d * puNumBound d + 1).size
    have hL : PolyBounded (fun inp : IMPdInput Γ d ↦ (encIn inp).length)
        (fun inp ↦ (encIn inp).length + 1) :=
      PolyBounded.self.add (.const 1)
    have hszB := ((PolyBounded.const ((d + 2) * (4 * d + Ksz + 4))).mul (hL.pow 2)).add (.const 16)
    have hunit := (((PolyBounded.const (12 * d)).mul hL).add
      ((PolyBounded.const 6).mul hszB)).add (.const 16)
    have hcnt := (PolyBounded.const (d + 1)).mul (hL.pow d)
    have hpEnc := hcnt.mul hunit
    have hcEnc := hcnt.mul ((((PolyBounded.const 4).mul hunit).add
      ((PolyBounded.const 2).mul hG_poly)).add (.const 16))
    exact ((((PolyBounded.const 4).mul hG_poly).add ((PolyBounded.const 16).mul hpEnc)).add
      ((PolyBounded.const 8).mul hcEnc)).add (.const 64)
  have hpush_div : ∀ (G : List RawPoly) (ls : List RawMonom) (s : DivState),
      ls.foldl (fun p μ ↦ (p.1, divMonomStep p.1 p.2 μ)) (G, s) =
        (G, ls.foldl (divMonomStep G) s) := by
    intro G ls s; induction ls generalizing s with
    | nil => rfl
    | cons a as ih => exact ih _
  have hlevel_poly : ∀ (m : ℕ) (hmd : m ≤ d) (stFn : IMPdInput Γ d → DivState),
      ComputableInPolyTime (fun inp ↦ (Gfn inp, stFn inp)) encIn encS →
      (∀ inp, active inp = true →
        ∃ D₀ N₀ : ℕ, 0 < D₀ ∧ 0 < N₀ ∧
          D₀ ≤ 2 ^ ((encIn inp).length * (encIn inp).length) ∧
          N₀ ≤ 2 ^ ((encIn inp).length * (encIn inp).length + (encIn inp).length) ∧
          PreLevelInv inp.inst d (Gfn inp) inp.poly D₀ N₀ m (stFn inp)) →
      ComputableInPolyTime
        (fun inp ↦ (Gfn inp,
          if active inp then divLevel (Gfn inp) inp.inst.numVars m (stFn inp) else stFn inp))
        encIn encS := by
    intro m hmd stFn hst_poly hinv
    have hlist : ComputableInPolyTime
        (fun inp : IMPdInput Γ d ↦
          if active inp then (enumMonomsDeg inp.inst.numVars m).reverse else [])
        encIn (encList encRawMonom) :=
      hact_poly.ite
        ((ComputableInPolyTime.listReverse encRawMonom).comp ((polytime_enumMonomsDeg m).comp hn))
        (ComputableInPolyTime.const (encOut := encList encRawMonom) [])
    have hstep_div : ComputableInPolyTime
        (fun x : (List RawPoly × DivState) × RawMonom ↦
          (x.1.1, divMonomStep x.1.1 x.1.2 x.2))
        (encPair encS encRawMonom) encS := polytime_divMonomStep
    have hfold := ComputableInPolyTime.foldl' hlist hst_poly
      (step := fun p μ ↦ (p.1, divMonomStep p.1 p.2 μ)) hstep_div
      (B := fun inp ↦ minorityBdiv hΓ d inp + (encS (Gfn inp, stFn inp)).length)
      (hBdiv_pb.add hst_poly.polyBounded_length)
      (fun inp i hi ↦ by
        by_cases ha : active inp = true
        · simp only [ha, ↓reduceIte] at hi ⊢
          have hha := ha
          simp only [active, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hha
          have hf_ne : inp.poly ≠ 0 := fun h0 ↦ by
            have : mvPolyToRaw inp.poly = [] := by rw [h0, mvPolyToRaw_zero]
            simp [this] at hha
          obtain ⟨B, hBd, hGb⟩ := minorityActive_basis hΓ d inp hha.2
          obtain ⟨D₀, N₀, hD₀, hN₀, hDle, hNle, hpre⟩ := hinv inp ha
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
            (divLevel_spec hGb hBd hf_ne hD₀ hN₀ hmd hpre).1 i hi
          rw [hpush_div]
          exact (minorityEncState_le hΓ d inp hDle hNle _ h1 h2 h3 h4 h5 h6).trans
            (Nat.le_add_right _ _)
        · have haf : active inp = false := Bool.eq_false_iff.2 ha
          simp [haf])
    refine hfold.of_enc_eq fun inp ↦ ?_
    cases active inp <;> simp [hpush_div, divLevel_eq_foldl]
  let runDown : ℕ → (IMPdInput Γ d → DivState) → IMPdInput Γ d → DivState :=
    fun m stFn inp ↦ if active inp then divDownFrom (Gfn inp) inp.inst.numVars m (stFn inp)
      else stFn inp
  have hdown_poly : ∀ (m : ℕ) (hmd : m ≤ d) (stFn : IMPdInput Γ d → DivState),
      ComputableInPolyTime (fun inp ↦ (Gfn inp, stFn inp)) encIn encS →
      (∀ inp, active inp = true →
        ∃ D₀ N₀ : ℕ, 0 < D₀ ∧ 0 < N₀ ∧
          D₀ ≤ 2 ^ ((encIn inp).length * (encIn inp).length) ∧
          N₀ ≤ 2 ^ ((encIn inp).length * (encIn inp).length + (encIn inp).length) ∧
          PreLevelInv inp.inst d (Gfn inp) inp.poly D₀ N₀ m (stFn inp)) →
      ComputableInPolyTime (fun inp ↦ (Gfn inp, runDown m stFn inp)) encIn encS := by
    intro m; induction m with
    | zero =>
      intro hmd stFn hst hinv
      exact hlevel_poly 0 hmd stFn hst hinv
    | succ m ih =>
      intro hmd stFn hst hinv
      let stNext : IMPdInput Γ d → DivState := fun inp ↦
        if active inp then divLevel (Gfn inp) inp.inst.numVars (m + 1) (stFn inp) else stFn inp
      have hnext_poly := hlevel_poly (m + 1) hmd stFn hst hinv
      have hnext_inv : ∀ inp, active inp = true →
          ∃ D₀ N₀ : ℕ, 0 < D₀ ∧ 0 < N₀ ∧
            D₀ ≤ 2 ^ ((encIn inp).length * (encIn inp).length) ∧
            N₀ ≤ 2 ^ ((encIn inp).length * (encIn inp).length + (encIn inp).length) ∧
            PreLevelInv inp.inst d (Gfn inp) inp.poly D₀ N₀ m (stNext inp) := by
        intro inp ha
        simp only [stNext, ha, ↓reduceIte]
        have hha := ha
        simp only [active, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hha
        have hf_ne : inp.poly ≠ 0 := fun h0 ↦ by
          have : mvPolyToRaw inp.poly = [] := by rw [h0, mvPolyToRaw_zero]
          simp [this] at hha
        obtain ⟨B, hBd, hGb⟩ := minorityActive_basis hΓ d inp hha.2
        obtain ⟨D₀, N₀, hD₀, hN₀, hDle, hNle, hpre⟩ := hinv inp ha
        exact ⟨D₀, N₀, hD₀, hN₀, hDle, hNle,
          (divLevel_spec hGb hBd hf_ne hD₀ hN₀ hmd hpre).2.1 m rfl⟩
      refine (ih (Nat.le_of_succ_le hmd) stNext hnext_poly hnext_inv).of_enc_eq fun inp ↦ ?_
      dsimp only [runDown, stNext]
      cases active inp <;> simp [divDownFrom_succ]
  let st0 : IMPdInput Γ d → DivState := fun inp ↦ (mvPolyToRaw inp.poly, ([], []))
  have hst0_poly : ComputableInPolyTime (fun inp ↦ (Gfn inp, st0 inp)) encIn encS :=
    hG.prod (hrf.prod (ComputableInPolyTime.const
      (encOut := encPair encRawPoly encRawCert) ([], [])))
  have hfin_poly : ComputableInPolyTime (fun inp ↦ runDown d st0 inp) encIn encDivState :=
    (hdown_poly d le_rfl st0 hst0_poly fun inp _ ↦
      init_preLevelInv inp (Gfn inp)).snd'
  let encCP := encPair encRawPoly encRawPoly
  have hfe_poly := (ComputableInPolyTime.listIsEmpty' (encPair encRawMonom encRat)).comp hrf
  have hG1_poly := hG.decide_eq'
    (ComputableInPolyTime.const (encOut := encList encRawPoly) ([[([], 1)]] : List RawPoly))
  have hsing1 : ComputableInPolyTime (fun inp : IMPdInput Γ d ↦ some [(mvPolyToRaw inp.poly,
      ([([], 1)] : RawPoly))]) encIn (encOption encRawCert) :=
    ((ComputableInPolyTime.optionSome encRawCert).comp ((ComputableInPolyTime.cons encCP).comp
      ((hrf.prod (ComputableInPolyTime.const (encOut := encRawPoly) ([([], 1)] : RawPoly))).prod
        (ComputableInPolyTime.const (encOut := encRawCert) [])))).of_enc_eq fun _ ↦ rfl
  have hre_poly := (ComputableInPolyTime.listIsEmpty' (encPair encRawMonom encRat)).comp
    hfin_poly.snd'.fst'
  have hrawOpt : ComputableInPolyTime
      (fun inp : IMPdInput Γ d ↦
        minorityProveRaw d inp.inst.numVars (Gfn inp) (mvPolyToRaw inp.poly))
      encIn (encOption encRawCert) :=
    (hfe_poly.ite (ComputableInPolyTime.const (encOut := encOption encRawCert) (some []))
      (hG1_poly.ite hsing1
        (hre_poly.ite ((ComputableInPolyTime.optionSome encRawCert).comp hfin_poly.snd'.snd')
          (ComputableInPolyTime.const (encOut := encOption encRawCert) none)))).of_enc_eq
      fun inp ↦ congrArg (encOption encRawCert) (by
        rw [minorityProveRaw_eq_ite]
        dsimp only [runDown, active, st0, Function.comp_apply]
        by_cases h1 : (mvPolyToRaw inp.poly).isEmpty = true
        · simp [h1]
        · have h1f : (mvPolyToRaw inp.poly).isEmpty = false := Bool.eq_false_iff.2 h1
          dsimp only [Gfn]
          by_cases h2 : minorityRawGB (minorityRawTemplates hΓ) d
              (instanceToRaw Γ inp.inst) = [[([], 1)]]
          · simp [h1f, h2]
          · simp [h1f, h2])
  refine (hn.prod hrawOpt).of_enc_eq fun inp ↦ ?_
  let n := inp.inst.numVars
  simp only [encCertOut_apply, encSigma_apply, encPair_apply]
  congr 1
  have hmpe : minorityProveMembership hΓ d inp =
      Option.map (rawToCert n)
        (minorityProveRaw d n (Gfn inp) (mvPolyToRaw inp.poly)) := rfl
  rw [hmpe]
  by_cases h1 : (mvPolyToRaw inp.poly).isEmpty = true
  · have hr1 : minorityProveRaw d n (Gfn inp) (mvPolyToRaw inp.poly) = some [] := by
      simp [minorityProveRaw_eq_ite, h1]
    rw [hr1]
    have hwf0 : ∀ p ∈ ([] : RawCert), RawPoly.WF n p.1 ∧ RawPoly.WF n p.2 := by simp
    change true :: encMembershipCert n (rawToCert n []) = true :: encRawCert []
    exact congrArg (true :: ·) (encMembershipCert_rawToCert hwf0)
  · have h1f : (mvPolyToRaw inp.poly).isEmpty = false := Bool.eq_false_iff.2 h1
    by_cases h2 : Gfn inp = [[([], 1)]]
    · have hwf_1 : ∀ p ∈ ([(mvPolyToRaw inp.poly, ([([], 1)] : RawPoly))] : RawCert),
          RawPoly.WF n p.1 ∧ RawPoly.WF n p.2 := fun p hp ↦ by
        rw [List.mem_singleton.1 hp]
        exact ⟨mvPolyToRaw_wf _,
          ⟨fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact ⟨RawMonom.wf_nil n, one_ne_zero⟩,
            List.pairwise_singleton _ _⟩⟩
      have hr2 : minorityProveRaw d n (Gfn inp) (mvPolyToRaw inp.poly) =
          some [(mvPolyToRaw inp.poly, [([], 1)])] := by
        simp [minorityProveRaw_eq_ite, h1f, h2]
      rw [hr2]
      change true :: encMembershipCert n (rawToCert n _) = true :: encRawCert _
      exact congrArg (true :: ·) (encMembershipCert_rawToCert hwf_1)
    · have hf_ne : inp.poly ≠ 0 := fun h0 ↦ h1 (by
        rw [h0, mvPolyToRaw_zero]; simp)
      obtain ⟨B, hBd, hGb⟩ := minorityActive_basis hΓ d inp h2
      obtain ⟨D₀, N₀, hD₀, hN₀, _, _, hinit⟩ := init_preLevelInv inp (Gfn inp)
      have hcw : ∀ m ≤ d, ∀ st, PreLevelInv inp.inst d (Gfn inp) inp.poly D₀ N₀ m st →
          ∀ pr ∈ (divDownFrom (Gfn inp) n m st).2.2, RawPoly.WF n pr.1 ∧ RawPoly.WF n pr.2 := by
        intro m; induction m with
        | zero =>
          intro hm st hst pr hpr
          have h := (divLevel_spec hGb hBd hf_ne hD₀ hN₀ hm hst).2.2 rfl
          exact ⟨(h.2.2.1 pr hpr).1, (h.2.2.1 pr hpr).2.1⟩
        | succ m ih =>
          intro hm st hst
          exact ih (Nat.le_of_succ_le hm) _
            ((divLevel_spec hGb hBd hf_ne hD₀ hN₀ hm hst).2.1 m rfl)
      set fin := divDownFrom (Gfn inp) n d (mvPolyToRaw inp.poly, ([], []))
      have hcert_wf : ∀ pr ∈ fin.2.2, RawPoly.WF n pr.1 ∧ RawPoly.WF n pr.2 :=
        hcw d le_rfl _ hinit
      have hr3 : minorityProveRaw d n (Gfn inp) (mvPolyToRaw inp.poly) =
          if fin.2.1.isEmpty then some fin.2.2 else none := by
        simp [minorityProveRaw_eq_ite, h1f, h2, fin]
      rw [hr3]
      by_cases hfe' : fin.2.1.isEmpty = true
      · rw [ite_eq_left hfe']
        change true :: encMembershipCert n (rawToCert n fin.2.2) = true :: encRawCert fin.2.2
        exact congrArg (true :: ·) (encMembershipCert_rawToCert hcert_wf)
      · rw [ite_eq_right hfe']; rfl

end DegreeByDegreeDivision

/-! ### Corollary 1.2 (`thm:Corollary_minority`) and Intended-Domain Non-Vacuity Witness -/

/-- **Corollary 1.2** (`thm:Corollary_minority`, `main.tex:98–100`):
Let `Γ` be a Boolean constraint language closed under the minority polymorphism. Then for every
fixed degree `d : ℕ`:
1. Bounded-degree ideal membership proofs (`IsGroebnerMembershipProof` relative to the `d`-truncated
   reduced monic `degLex` Gröbner basis `minorityTruncatedGB hΓ d`, and `IsMembershipProof`) for
   `IMPd Γ d` are computable in polynomial time (`Turing.MultiTapeTM.ComputableInPolyTime`) on a
   deterministic multi-tape Turing machine.
2. The decision problem `IMPd Γ d` belongs to the complexity class `Cslib.Complexity.P`. -/
theorem thm_Corollary_minority {Γ : Language booleanDomain} (hΓ : Γ.IsMinorityClosed) (d : ℕ) :
    (∃ prove : (inp : IMPdInput Γ d) →
        Option (List (MvPolynomial (Fin inp.inst.numVars) ℚ ×
                      MvPolynomial (Fin inp.inst.numVars) ℚ)),
      ComputableInPolyTime
        (fun inp ↦ (⟨inp.inst.numVars, prove inp⟩ :
          Σ n, Option (List (MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ))))
        (encIMPdInput Γ d) encCertOut ∧
      ∀ inp : IMPdInput Γ d,
        (inp ∈ IMPd Γ d → ∃ cert, prove inp = some cert ∧
          IsGroebnerMembershipProof inp.inst (minorityTruncatedGB hΓ d inp.inst) inp.poly cert ∧
          IsMembershipProof inp.inst inp.poly cert) ∧
        (inp ∉ IMPd Γ d → prove inp = none)) ∧
    IMPd Γ d ∈ Cslib.Complexity.P (encIMPdInput Γ d) := by
  have hpoly := polytime_minorityProveMembership hΓ d
  refine ⟨⟨minorityProveMembership hΓ d, hpoly, fun inp ↦
    ⟨(minorityProveMembership_spec hΓ d inp).1, (minorityProveMembership_spec hΓ d inp).2.1⟩⟩,
    impd_mem_P_of_cert_finder hpoly fun inp ↦ ?_⟩
  refine ⟨fun hm ↦ ?_, (minorityProveMembership_spec hΓ d inp).2.1⟩
  obtain ⟨cert, heq, _, hmp⟩ := (minorityProveMembership_spec hΓ d inp).1 hm
  exact ⟨cert, heq, hmp⟩

/-- Unconditional non-degenerate intended-domain witness exercising Theorem 1.1
(`thm_MainTheorem`), Theorem 3.7 (`thm_correctness_algorithm`), and Corollary 1.2
(`thm_Corollary_minority`) on the 5-variable Boolean 3-XOR language `appendixMinorityLang` at
degree `d = 2`, exhibiting both a nonzero quadratic polynomial in `I_C` (receiving a nonempty
bounded-degree Gröbner membership proof) and a linear polynomial outside `I_C` (rejected). -/
theorem minority_headline_nonvacuity :
    appendixMinorityLang.IsMinorityClosed ∧
    appendixMinorityInst.numVars = 5 ∧
    appendixMinorityInst.solutions.Nonempty ∧
    IsTruncatedReducedGroebnerBasis _root_.MonomialOrder.degLex 2
      (minorityTruncatedGB appendixMinorityLang_isMinorityClosed 2 appendixMinorityInst :
        Set (MvPolynomial (Fin appendixMinorityInst.numVars) ℚ))
      appendixMinorityInst.combinatorialIdeal ∧
    IMPd appendixMinorityLang 2 ∈
      Cslib.Complexity.P (encIMPdInput appendixMinorityLang 2) ∧
    (∃ inpYes : IMPdInput appendixMinorityLang 2,
      inpYes.inst = appendixMinorityInst ∧
      inpYes.poly ≠ 0 ∧
      inpYes ∈ IMPd appendixMinorityLang 2 ∧
      ∃ cert, minorityProveMembership appendixMinorityLang_isMinorityClosed 2 inpYes = some cert ∧
        cert ≠ [] ∧
        IsGroebnerMembershipProof inpYes.inst
          (minorityTruncatedGB appendixMinorityLang_isMinorityClosed 2 inpYes.inst)
          inpYes.poly cert) ∧
    (∃ inpNo : IMPdInput appendixMinorityLang 2,
      inpNo.inst = appendixMinorityInst ∧
      inpNo ∉ IMPd appendixMinorityLang 2 ∧
      minorityProveMembership appendixMinorityLang_isMinorityClosed 2 inpNo = none) := by
  obtain ⟨hsol, hgb, _, _, _, hq_mem, _⟩ := appendix_minority_example_verified
  have hcor := thm_Corollary_minority appendixMinorityLang_isMinorityClosed 2
  -- Nonzero quadratic polynomial `fYes = X 2 ^ 2 - X 2 ∈ I_C` (and `hq_mem` is also in `I_C`)!
  let fYes : MvPolynomial (Fin 5) ℚ := X 0 * X 2 + X 0 * X 3 + X 2 * X 3 -
    C (1 / 2 : ℚ) * (X 0 + X 2 + X 3)
  have hfYes_deg : fYes.totalDegree ≤ 2 := by
    have hmon2 : ∀ i j : Fin 5, ((X i : MvPolynomial (Fin 5) ℚ) * X j).totalDegree ≤ 2 :=
      fun i j ↦ (totalDegree_mul _ _).trans (by simp [totalDegree_X])
    have hlin : (C (1 / 2 : ℚ) * ((X 0 : MvPolynomial (Fin 5) ℚ) + X 2 + X 3)).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (by
        rw [totalDegree_C, zero_add]
        exact (totalDegree_add _ _).trans (max_le
          ((totalDegree_add _ _).trans (by simp [totalDegree_X])) (by simp [totalDegree_X])))
    exact (totalDegree_sub _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le
        ((totalDegree_add _ _).trans (max_le (hmon2 0 2) (hmon2 0 3))) (hmon2 2 3))) hlin)
  have hfYes_ne : fYes ≠ 0 := by
    intro h0
    have hc := congrArg (eval (![1, 0, 0, 0, 0] : Fin 5 → ℚ)) h0
    norm_num [fYes] at hc
  have hfYes_mem : fYes ∈ appendixMinorityInst.combinatorialIdeal := by
    refine (Instance.mem_combinatorialIdeal_iff (C := appendixMinorityInst)).2
      fun (φ : Fin 5 → booleanDomain) hφ ↦ ?_
    let cEven : Constraint appendixMinorityLang 5 :=
      ⟨relXor3Even, relXor3Even_mem_appendixMinorityLang, ![0, 2, 3]⟩
    let cOdd : Constraint appendixMinorityLang 5 :=
      ⟨relXor3Odd, relXor3Odd_mem_appendixMinorityLang, ![1, 2, 4]⟩
    have h023 : xor (booleanDomainEquivBool (φ 0))
        (xor (booleanDomainEquivBool (φ 2)) (booleanDomainEquivBool (φ 3))) = false :=
      (Finset.mem_filter.1
        ((Instance.mem_solutions_iff (C := appendixMinorityInst)).1 hφ cEven
          (Finset.mem_insert_self cEven {cOdd}))).2
    have hb : ∀ j : Fin 5, (φ j : ℚ) = boolToRat (booleanDomainEquivBool (φ j)) := fun j ↦ by
      rcases mem_booleanDomain_iff.1 (φ j).2 with h0 | h1
      · have : φ j = ⟨0, by simp⟩ := Subtype.ext h0
        simp [this, booleanDomainEquivBool_zero, boolToRat_false]
      · have : φ j = ⟨1, by simp⟩ := Subtype.ext h1
        simp [this, booleanDomainEquivBool_one, boolToRat_true]
    change eval (fun i : Fin 5 ↦ (φ i : ℚ)) fYes = 0
    have hev5 : ∀ (v : Fin 5 → ℚ) (i : Fin 5), eval v (X i) = v i := fun _ i ↦ eval_X i
    simp only [fYes, map_sub, map_add, map_mul, eval_C, hev5, hb 0, hb 2, hb 3]
    generalize booleanDomainEquivBool (φ 0) = b0 at h023 ⊢
    generalize booleanDomainEquivBool (φ 2) = b2 at h023 ⊢
    generalize booleanDomainEquivBool (φ 3) = b3 at h023 ⊢
    cases b0 <;> cases b2 <;> cases b3 <;>
      (revert h023; norm_num [boolToRat_false, boolToRat_true])
  let inpYes : IMPdInput appendixMinorityLang 2 := ⟨appendixMinorityInst, fYes, hfYes_deg⟩
  have hinpYes : inpYes ∈ IMPd appendixMinorityLang 2 := mem_impd_iff.2 hfYes_mem
  obtain ⟨cert, hcert_eq, hcert_gr, _⟩ :=
    (minorityProveMembership_spec appendixMinorityLang_isMinorityClosed 2 inpYes).1 hinpYes
  have hcert_ne : cert ≠ [] := by
    rintro rfl
    have h0 := hcert_gr.1.1
    simp only [List.map_nil, List.sum_nil] at h0
    exact hfYes_ne h0
  let fNo : MvPolynomial (Fin 5) ℚ := X 2
  have hfNo_deg : fNo.totalDegree ≤ 2 := by simp [fNo, totalDegree_X]
  let φ₁ : Fin 5 → booleanDomain :=
    ![⟨1, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩]
  have hφ₁ : φ₁ ∈ appendixMinorityInst.solutions := by
    refine (Instance.mem_solutions_iff (C := appendixMinorityInst)).2 fun c hc ↦ ?_
    rcases Finset.mem_insert.1 hc with rfl | hc'
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩
    · rw [Finset.mem_singleton.1 hc']
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩
  have hfNo_not : fNo ∉ appendixMinorityInst.combinatorialIdeal := fun hm ↦ by
    have h0 : eval (fun i : Fin 5 ↦ (φ₁ i : ℚ)) fNo = 0 :=
      (Instance.mem_combinatorialIdeal_iff (C := appendixMinorityInst)).1 hm φ₁ hφ₁
    simp [fNo, eval_X, φ₁] at h0
  let inpNo : IMPdInput appendixMinorityLang 2 := ⟨appendixMinorityInst, fNo, hfNo_deg⟩
  have hinpNo : inpNo ∉ IMPd appendixMinorityLang 2 := mt mem_impd_iff.1 hfNo_not
  exact ⟨appendixMinorityLang_isMinorityClosed, rfl, hsol, hgb, hcor.2,
    ⟨inpYes, rfl, hfYes_ne, hinpYes, cert, hcert_eq, hcert_ne, hcert_gr⟩,
    ⟨inpNo, rfl, hinpNo,
      (minorityProveMembership_spec appendixMinorityLang_isMinorityClosed 2 inpNo).2.1
        hinpNo⟩⟩

end Papers.arxiv_2410_22102
