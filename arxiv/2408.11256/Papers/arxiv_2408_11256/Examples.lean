module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Broderius, Alastair Fletcher, "An
   analogue of Green's Functions for Quasiregular Maps", arXiv:2408.11256v1,
   https://arxiv.org/abs/2408.11256v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11256.FixedPointClassification
public import Papers.arxiv_2408_11256.Prelims
public import Papers.arxiv_2408_11256.RealSlice

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Examples of Quasiregular Quadratic Dynamics (Theorem 1.4 (a), (b), and (c) Existence)

Formalization of Section 7 (`\label{sec:examples}`, `BF_greens.tex` lines 821–864) and
Theorem 1.4 (`\label{thm:examples}`, `BF_greens.tex` lines 177–185) of Broderius and Fletcher,
*An analogue of Green's functions for quasiregular maps* (`arXiv:2408.11256`), under standard Lean
axioms (see `ExampleStableManifold` for Proposition 7.1 and the local $C^\infty$ stable
manifold of $H_{5, 0, -0.1}$):

- **Theorem 1.4 (a)**: For every $K > 1$, $\theta \in \mathbb{R}$, and $c \in \mathbb{C}$,
  $H_{K,\theta,c}$ has at most $4$ fixed points in $\mathbb{C}$ (`finite_fixedPtSet_qrQuad`,
  `ncard_fixedPtSet_qrQuad_le_four`), and $2$, $3$, and $4$ fixed points are all realized
  (`exists_ncard_fixedPtSet_eq_two_three_four`).
- **Theorem 1.4 (b)**: Analysis of $H_{1/2, 0, -3/2 - i/2}$ and its linear conjugate
  $H_{2, \pi/2, -3/8 - i/8}$, exhibiting an attracting fixed point $z_0 \approx -1.195 - 0.228i$
  while $0 \notin BO(H_{1/2, 0, -3/2 - i/2})$ (`-3/8 - i/8 \notin \mathcal{M}_{2, \pi/2}`),
  together with the exact eighth-iterate comparison $H_{1/2, 0, -3/2 - i/2}^8(z_0) = z_0$ versus
  $H_{1/2, 0, -3/2 - i/2}^8(0)$ (`\eqref{eq:examples1}`).
- **Theorem 1.4 (c) (existence & real slice)**: For every $K > 1$ and $\theta \in \mathbb{R}$, there
  exist $c, z \in \mathbb{C}$ such that $z$ is a saddle fixed point of $H_{K,\theta,c}$
  (`exists_saddle_fixedPt_forall`), together with the real-axis conjugacy to $P_{-2.5}$
  (`qrQuad_five_real_conj`) and total disconnectedness of $BO(H_{5, 0, -0.1}) \cap \mathbb{R}$
  (`isTotallyDisconnected_boundedOrbitSet_five_inter_real`).
-/

public section

namespace Papers.arxiv_2408_11256

open Set Filter Topology Metric Polynomial
open scoped ComplexConjugate

/-! ### 1. Theorem 1.4 (a): Global Fixed-Point Count Bound `≤ 4` -/

private lemma rot_sq (θ : ℝ) (w : ℂ) : (rot θ w) ^ 2 = rot (2 * θ) (w ^ 2) := by
  simp only [rot_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf

private lemma rot_injective (θ : ℝ) : Function.Injective (rot θ) := fun z₁ z₂ h ↦ by
  simpa [rot_neg_rot] using congrArg (rot (-θ)) h

private lemma qrQuad_fixedPt_rot_iff (K θ : ℝ) (c z : ℂ) :
    qrQuad K θ c z = z ↔
      let w := rot (-θ) z
      let c' := rot (-2 * θ) c
      let e := rot (-θ) 1
      w.im ^ 2 - e.im * w.im = K ^ 2 * w.re ^ 2 - e.re * w.re + c'.re ∧
        (2 * K * w.re - e.re) * w.im = e.im * w.re - c'.im := by
  dsimp only; set w := rot (-θ) z; set c' := rot (-2 * θ) c; set e := rot (-θ) 1
  have h1 : qrQuad K θ c z = z ↔
      rot (2 * θ) ((stretchMap K 0 w) ^ 2) + c = rot (2 * θ) (e * w) := by
    rw [qrQuad_apply, quadPoly_apply, stretchMap_apply_eq_rot_conj, rot_sq]
    change rot (2 * θ) ((stretchMap K 0 w) ^ 2) + c = z ↔ _
    have hrew : rot θ w = rot (2 * θ) (e * w) := by
      simp only [e, rot_apply, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg,
        mul_one]
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
    rw [← rot_rot_neg θ z, hrew]
  have h2 : rot (2 * θ) ((stretchMap K 0 w) ^ 2) + c = rot (2 * θ) (e * w) ↔
      (stretchMap K 0 w) ^ 2 + c' = e * w := by
    simp only [c', rot_apply, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg]
    set z₁ := Complex.exp (Complex.I * (2 * ↑θ))
    have hz₁ : z₁ ≠ 0 := Complex.exp_ne_zero _
    have hinv : Complex.exp (Complex.I * (-2 * ↑θ)) = z₁⁻¹ := by
      rw [show (-2 * (θ : ℂ)) = -(2 * ↑θ) by ring, mul_neg, Complex.exp_neg]
    rw [hinv]; constructor
    · intro h; apply mul_left_cancel₀ hz₁
      calc z₁ * ((stretchMap K 0 w) ^ 2 + z₁⁻¹ * c)
          = z₁ * (stretchMap K 0 w) ^ 2 + (z₁ * z₁⁻¹) * c := by ring
        _ = z₁ * (e * w) := by rw [mul_inv_cancel₀ hz₁, one_mul]; exact h
    · intro h
      calc
        z₁ * (stretchMap K 0 w) ^ 2 + c =
            z₁ * ((stretchMap K 0 w) ^ 2 + z₁⁻¹ * c) := by
          rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hz₁, one_mul]
        _ = z₁ * (e * w) := by rw [h]
  rw [h1, h2, Complex.ext_iff, stretchMap_zero_phase]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
  exact ⟨fun ⟨hre, him⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hre, him⟩ ↦ ⟨by linarith, by linarith⟩⟩

private noncomputable def fixedPtElimPoly (K α β a b : ℝ) : Polynomial ℝ :=
  (C (2 * K) * X - C α) ^ 2 * (C (K ^ 2) * X ^ 2 - C α * X + C a) +
    C β * (C (2 * K) * X - C α) * (C β * X - C b) - (C β * X - C b) ^ 2

private lemma fixedPtElimPoly_eval (K α β a b u : ℝ) :
    (fixedPtElimPoly K α β a b).eval u =
      (2 * K * u - α) ^ 2 * (K ^ 2 * u ^ 2 - α * u + a) +
        β * (2 * K * u - α) * (β * u - b) - (β * u - b) ^ 2 := by simp [fixedPtElimPoly]

private lemma fixedPtElimPoly_eval_eq_zero {K α β a b u v : ℝ}
    (hre : v ^ 2 - β * v = K ^ 2 * u ^ 2 - α * u + a)
    (him : (2 * K * u - α) * v = β * u - b) :
    (fixedPtElimPoly K α β a b).eval u = 0 := by
  rw [fixedPtElimPoly_eval, ← him]; linear_combination -(2 * K * u - α) ^ 2 * hre

private lemma fixedPtElimPoly_deg_and_coeff_four (K α β a b : ℝ) :
    (fixedPtElimPoly K α β a b).natDegree ≤ 4 ∧
      (fixedPtElimPoly K α β a b).coeff 4 = 4 * K ^ 4 := by
  have hp₁_deg : ((C (2 * K) * X - C α) ^ 2).natDegree ≤ 2 := by compute_degree!
  have hp₂_deg : (C (K ^ 2) * X ^ 2 - C α * X + C a).natDegree ≤ 2 := by compute_degree!
  have hq₁_deg : (C β * (C (2 * K) * X - C α) * (C β * X - C b)).natDegree ≤ 2 := by compute_degree!
  have hq₂_deg : ((C β * X - C b) ^ 2).natDegree ≤ 2 := by compute_degree!
  have hdeg : (fixedPtElimPoly K α β a b).natDegree ≤ 4 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le (natDegree_mul_le.trans (by omega)) (hq₁_deg.trans (by omega))))
      (hq₂_deg.trans (by omega)))
  have hp₁_c2 : ((C (2 * K) * X - C α) ^ 2).coeff 2 = 4 * K ^ 2 := by
    have hanti2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
    rw [sq, coeff_mul, hanti2]
    simp only [coeff_sub, coeff_C_mul, coeff_X, coeff_C]; norm_num; ring
  have hp₂_c2 : (C (K ^ 2) * X ^ 2 - C α * X + C a).coeff 2 = K ^ 2 := by simp [-map_pow]
  have h0_of : ∀ {q : Polynomial ℝ} {n : ℕ}, q.natDegree < n → q.coeff n = 0 :=
    fun h ↦ coeff_eq_zero_of_natDegree_lt h
  have hp₁_c3 : ((C (2 * K) * X - C α) ^ 2).coeff 3 = 0 := h0_of (hp₁_deg.trans_lt (by omega))
  have hp₁_c4 : ((C (2 * K) * X - C α) ^ 2).coeff 4 = 0 := h0_of (hp₁_deg.trans_lt (by omega))
  have hp₂_c3 : (C (K ^ 2) * X ^ 2 - C α * X + C a).coeff 3 = 0 :=
    h0_of (hp₂_deg.trans_lt (by omega))
  have hp₂_c4 : (C (K ^ 2) * X ^ 2 - C α * X + C a).coeff 4 = 0 :=
    h0_of (hp₂_deg.trans_lt (by omega))
  have hanti4 : Finset.antidiagonal 4 = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := rfl
  refine ⟨hdeg, ?_⟩
  unfold fixedPtElimPoly
  rw [coeff_sub, coeff_add, h0_of (hq₁_deg.trans_lt (by omega)),
    h0_of (hq₂_deg.trans_lt (by omega)), add_zero, sub_zero, coeff_mul, hanti4]
  simp only [Finset.mem_insert, Prod.mk.injEq, OfNat.zero_ne_ofNat, Finset.mem_singleton,
    Nat.reduceEqDiff, and_self, or_self, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton]
  rw [hp₁_c2, hp₂_c2, hp₁_c3, hp₁_c4, hp₂_c3, hp₂_c4]
  ring

private lemma fixedPtElimPoly_natDegree_eq_four {K : ℝ} (hK : 0 < K) (α β a b : ℝ) :
    (fixedPtElimPoly K α β a b).natDegree = 4 := by
  obtain ⟨hle, hc4⟩ := fixedPtElimPoly_deg_and_coeff_four K α β a b
  exact le_antisymm hle (le_natDegree_of_ne_zero (by rw [hc4]; positivity))

private lemma fixedPtElimPoly_ne_zero {K : ℝ} (hK : 0 < K) (α β a b : ℝ) :
    fixedPtElimPoly K α β a b ≠ 0 := fun h0 ↦ by
  have hdeg := fixedPtElimPoly_natDegree_eq_four hK α β a b; rw [h0, natDegree_zero] at hdeg; omega

private lemma dvd_fixedPtElimPoly_sq_of_singular {K α β a b u₀ : ℝ}
    (hu : 2 * K * u₀ - α = 0) (hb : β * u₀ - b = 0) :
    (X - C u₀) ^ 2 ∣ fixedPtElimPoly K α β a b := by
  have hd1 : X - C u₀ ∣ C (2 * K) * X - C α := dvd_iff_isRoot.mpr (by simp [hu])
  have hd2 : X - C u₀ ∣ C β * X - C b := dvd_iff_isRoot.mpr (by simp [hb])
  have hd12 : (X - C u₀) ^ 2 ∣ (C (2 * K) * X - C α) * (C β * X - C b) := by
    rw [sq]; exact mul_dvd_mul hd1 hd2
  unfold fixedPtElimPoly; rw [mul_assoc (C β)]
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd1 2) _)
    (dvd_mul_of_dvd_right hd12 _)) (pow_dvd_pow_of_dvd hd2 2)

private noncomputable def imagQuadPoly (β k : ℝ) : Polynomial ℝ := X ^ 2 - C β * X - C k

private lemma imagQuadPoly_eval (β k v : ℝ) :
    (imagQuadPoly β k).eval v = v ^ 2 - β * v - k := by simp [imagQuadPoly]

private lemma imagQuadPoly_natDegree (β k : ℝ) : (imagQuadPoly β k).natDegree = 2 := by
  have hle : (imagQuadPoly β k).natDegree ≤ 2 := by unfold imagQuadPoly; compute_degree!
  exact le_antisymm hle (le_natDegree_of_ne_zero (by simp [imagQuadPoly]))

private lemma imagQuadPoly_ne_zero (β k : ℝ) : imagQuadPoly β k ≠ 0 := fun h0 ↦ by
  have hdeg := imagQuadPoly_natDegree β k; rw [h0, natDegree_zero] at hdeg; omega

private lemma imagQuadPoly_roots_toFinset_card_le_two (β k : ℝ) :
    (imagQuadPoly β k).roots.toFinset.card ≤ 2 :=
  (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans_eq (imagQuadPoly_natDegree β k))

private lemma exists_fixedPt_finset_card_le_four {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    ∃ F : Finset ℂ, (↑F : Set ℂ) = fixedPtSet (qrQuad K θ c) ∧ F.card ≤ 4 := by
  have hK0 : 0 < K := zero_lt_one.trans hK; have h2K : 2 * K ≠ 0 := by positivity
  set c' := rot (-2 * θ) c; set e := rot (-θ) 1
  set P := fixedPtElimPoly K e.re e.im c'.re c'.im
  have hP0 : P ≠ 0 := fixedPtElimPoly_ne_zero hK0 _ _ _ _
  let u₀ : ℝ := e.re / (2 * K)
  let Q := imagQuadPoly e.im (K ^ 2 * u₀ ^ 2 - e.re * u₀ + c'.re)
  let U : Finset ℝ := P.roots.toFinset; let V : Finset ℝ := Q.roots.toFinset
  let f : ℝ × ℝ → ℂ := fun p ↦ rot θ ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))
  let gSing : ℝ → ℝ × ℝ := fun u ↦ (u, (e.im * u - c'.im) / (2 * K * u - e.re))
  have hfin : (fixedPtSet (qrQuad K θ c)).Finite := by
    refine (((U ×ˢ V).finite_toSet.image f).union ((U.finite_toSet.image gSing).image f)).subset ?_
    intro z hz; rw [mem_fixedPtSet_iff, qrQuad_fixedPt_rot_iff] at hz
    rcases hz with ⟨hre, him⟩; set w := rot (-θ) z
    have hzw : f (w.re, w.im) = z := by
      dsimp only [f]; rw [mul_comm Complex.I, Complex.re_add_im, rot_rot_neg]
    have hu_mem : w.re ∈ U :=
      Multiset.mem_toFinset.mpr ((mem_roots hP0).mpr (fixedPtElimPoly_eval_eq_zero hre him))
    by_cases hsing : 2 * K * w.re - e.re = 0
    · left; have hwu₀ : w.re = u₀ := eq_div_of_mul_eq (by positivity) (by linear_combination hsing)
      have hv_mem : w.im ∈ V := by
        refine Multiset.mem_toFinset.mpr ((mem_roots (imagQuadPoly_ne_zero _ _)).mpr ?_)
        rw [IsRoot.def, imagQuadPoly_eval, ← hwu₀]; linarith
      exact ⟨(w.re, w.im), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hu_mem, hv_mem⟩), hzw⟩
    · right; have hwv : w.im = (e.im * w.re - c'.im) / (2 * K * w.re - e.re) :=
        eq_div_of_mul_eq hsing (by rw [mul_comm]; exact him)
      exact ⟨(w.re, (e.im * w.re - c'.im) / (2 * K * w.re - e.re)),
        ⟨w.re, Finset.mem_coe.mpr hu_mem, rfl⟩, by rw [← hwv]; exact hzw⟩
  let F : Finset ℂ := hfin.toFinset
  refine ⟨F, hfin.coe_toFinset, ?_⟩
  let uOf : ℂ → ℝ := fun z ↦ (rot (-θ) z).re
  have hmaps : ∀ z ∈ F, uOf z ∈ U := fun z hz ↦ by
    rw [Finite.mem_toFinset, mem_fixedPtSet_iff, qrQuad_fixedPt_rot_iff] at hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hP0).mpr (fixedPtElimPoly_eval_eq_zero hz.1 hz.2))
  have hsum_eq : F.card = ∑ u ∈ U, (F.filter (fun z ↦ uOf z = u)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext z; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hz ↦ ⟨uOf z, hmaps z hz, hz, rfl⟩, fun ⟨_, _, hz, _⟩ ↦ hz⟩
    · intro u₁ _ u₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro z hz₁ hz₂; rw [Finset.mem_filter] at hz₁ hz₂; exact hne (hz₁.2.symm.trans hz₂.2)
  have hfiber_le : ∀ u ∈ U, (F.filter (fun z ↦ uOf z = u)).card ≤ P.roots.count u := by
    intro u hu
    have hcount_pos : 1 ≤ P.roots.count u := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hu)
    by_cases hu_eq : u = u₀
    · subst hu_eq
      rcases (F.filter (fun z ↦ uOf z = u₀)).eq_empty_or_nonempty with hemp | ⟨z₀, hz₀⟩
      · simp [hemp]
      · rw [Finset.mem_filter, Finite.mem_toFinset, mem_fixedPtSet_iff,
          qrQuad_fixedPt_rot_iff] at hz₀
        obtain ⟨⟨_, him₀⟩, hu₀_re⟩ := hz₀
        have hu_sing : 2 * K * u₀ - e.re = 0 := by dsimp [u₀]; field_simp [hK0.ne']; ring
        have hb_sing : e.im * u₀ - c'.im = 0 := by
          have : (2 * K * u₀ - e.re) * (rot (-θ) z₀).im = e.im * u₀ - c'.im := by
            simpa only [uOf, hu₀_re] using him₀
          rw [hu_sing, zero_mul] at this; exact this.symm
        have hdvd : (X - C u₀) ^ 2 ∣ P := dvd_fixedPtElimPoly_sq_of_singular hu_sing hb_sing
        have hcount_ge2 : 2 ≤ P.roots.count u₀ := by
          rw [Polynomial.count_roots]
          have hnotle := (Polynomial.rootMultiplicity_le_iff hP0 u₀ 1).not.mpr (not_not.mpr hdvd)
          omega
        let g : ℂ → ℝ := fun z ↦ (rot (-θ) z).im
        have hg_inj : Set.InjOn g ↑(F.filter (fun z ↦ uOf z = u₀)) := fun z₁ hz₁ z₂ hz₂ hgim ↦ by
          rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
          exact rot_injective (-θ) (Complex.ext (hz₁.2.trans hz₂.2.symm) hgim)
        have hg_maps : Set.MapsTo g ↑(F.filter (fun z ↦ uOf z = u₀)) ↑Q.roots.toFinset := by
          intro z hz
          rw [Finset.mem_coe, Finset.mem_filter, Finite.mem_toFinset, mem_fixedPtSet_iff,
            qrQuad_fixedPt_rot_iff] at hz
          obtain ⟨⟨hre, _⟩, hzu⟩ := hz
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (imagQuadPoly_ne_zero _ _),
            IsRoot.def, imagQuadPoly_eval]
          change (g z) ^ 2 - e.im * g z = K ^ 2 * (uOf z) ^ 2 - e.re * uOf z + c'.re at hre
          rw [hzu] at hre; linarith
        exact (Finset.card_le_card_of_injOn (f := g) hg_maps hg_inj).trans
          ((imagQuadPoly_roots_toFinset_card_le_two _ _).trans hcount_ge2)
    · have hsub1 : (F.filter (fun z ↦ uOf z = u)).card ≤ 1 := by
        rw [Finset.card_le_one]; intro z₁ hz₁ z₂ hz₂
        rw [Finset.mem_filter, Finite.mem_toFinset, mem_fixedPtSet_iff,
          qrQuad_fixedPt_rot_iff] at hz₁ hz₂
        obtain ⟨⟨_, him1⟩, hzu1⟩ := hz₁; obtain ⟨⟨_, him2⟩, hzu2⟩ := hz₂
        have hsing : 2 * K * u - e.re ≠ 0 := fun h ↦ hu_eq (eq_div_of_mul_eq h2K (by linarith))
        have hv1 : (rot (-θ) z₁).im = (e.im * u - c'.im) / (2 * K * u - e.re) := by
          change (2 * K * uOf z₁ - e.re) * (rot (-θ) z₁).im = e.im * uOf z₁ - c'.im at him1
          rw [hzu1] at him1; exact eq_div_of_mul_eq hsing (by rw [mul_comm]; exact him1)
        have hv2 : (rot (-θ) z₂).im = (e.im * u - c'.im) / (2 * K * u - e.re) := by
          change (2 * K * uOf z₂ - e.re) * (rot (-θ) z₂).im = e.im * uOf z₂ - c'.im at him2
          rw [hzu2] at him2; exact eq_div_of_mul_eq hsing (by rw [mul_comm]; exact him2)
        exact rot_injective (-θ) (Complex.ext (hzu1.trans hzu2.symm) (hv1.trans hv2.symm))
      exact hsub1.trans hcount_pos
  calc F.card
      = ∑ u ∈ U, (F.filter (fun z ↦ uOf z = u)).card := hsum_eq
    _ ≤ ∑ u ∈ U, P.roots.count u := Finset.sum_le_sum hfiber_le
    _ = Multiset.card P.roots := Multiset.sum_count_eq_card (fun _ h ↦ Multiset.mem_toFinset.mpr h)
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = 4 := fixedPtElimPoly_natDegree_eq_four hK0 _ _ _ _

/-- **Theorem 1.4 (a) (finiteness)** (`\label{thm:examples}` (a)): for every $K > 1$,
$\theta \in \mathbb{R}$, and $c \in \mathbb{C}$, $H_{K,\theta,c}$ has finitely many fixed points. -/
theorem finite_fixedPtSet_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    (fixedPtSet (qrQuad K θ c)).Finite := by
  obtain ⟨F, hF, _⟩ := exists_fixedPt_finset_card_le_four hK θ c
  rw [← hF]; exact F.finite_toSet

/-- **Theorem 1.4 (a) (sharp upper bound)** (`\label{thm:examples}` (a)): for every $K > 1$,
$\theta \in \mathbb{R}$, and $c \in \mathbb{C}$, $H_{K,\theta,c}$ has at most $4$ fixed points
in $\mathbb{C}$. -/
theorem ncard_fixedPtSet_qrQuad_le_four {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    (fixedPtSet (qrQuad K θ c)).ncard ≤ 4 := by
  obtain ⟨F, hF, hcard⟩ := exists_fixedPt_finset_card_le_four hK θ c
  rw [← hF, Set.ncard_coe_finset]; exact hcard

/-- **Theorem 1.4 (a)** (`\label{thm:examples}` (a)): There exist parameters $K > 1$,
$\theta \in (-\pi/2, \pi/2]$, and $c \in \mathbb{C}$ such that $H_{K,\theta,c}$ has $2$, $3$, or
$4$ fixed points in $\mathbb{C}$, and $4$ is the maximum possible. -/
theorem exists_ncard_fixedPtSet_eq_two_three_four :
    (∀ m ∈ ({2, 3, 4} : Set ℕ),
      ∃ (K : ℝ) (_ : 1 < K) (θ : ℝ) (_ : θ ∈ Set.Ioc (-Real.pi / 2) (Real.pi / 2)) (c : ℂ),
        (fixedPtSet (qrQuad K θ c)).ncard = m) ∧
    (∀ (K : ℝ) (_ : 1 < K) (θ : ℝ) (c : ℂ), (fixedPtSet (qrQuad K θ c)).ncard ≤ 4) := by
  refine ⟨fun m hm ↦ ?_, fun K hK θ c ↦ ncard_fixedPtSet_qrQuad_le_four hK θ c⟩
  obtain ⟨c, hc⟩ := exists_real_params_ncard_fixedPtSet_eq (by norm_num : (1 : ℝ) < 2) hm
  exact ⟨2, by norm_num, 0, ⟨by linarith [Real.pi_pos], by positivity⟩, (c : ℂ), hc⟩

/-! ### 2. Theorem 1.4 (b): Attracting Fixed Point Outside the Mandelbrot Set -/

/-- Explicit linear conjugacy $H_{1/2, 0, -3/2 - i/2}(z) / 4 =
$H_{2, \pi/2, -3/8 - i/8}(z / 4)$ (`BF_greens.tex` line 827). -/
theorem qrQuad_half_zero_example_conj (z : ℂ) :
    qrQuad (1 / 2) 0 ((-3 / 2 : ℂ) - Complex.I / 2) z / 4 =
      qrQuad 2 (Real.pi / 2) ((-3 / 8 : ℂ) - Complex.I / 8) (z / 4) := by
  have hc : ((-3 / 2 : ℂ) - Complex.I / 2) / 4 = (-3 / 8 : ℂ) - Complex.I / 8 := by
    apply Complex.ext <;> simp <;> norm_num
  rw [← hc]; exact qrQuad_half_zero_conj ((-3 / 2 : ℂ) - Complex.I / 2) z

/-- Iterate conjugacy $H_{1/2, 0, -3/2 - i/2}^n(z) / 4 =
$H_{2, \pi/2, -3/8 - i/8}^n(z / 4)$. -/
theorem qrQuad_half_zero_example_iterate_conj (z : ℂ) (n : ℕ) :
    (qrQuad (1 / 2) 0 ((-3 / 2 : ℂ) - Complex.I / 2))^[n] z / 4 =
      (qrQuad 2 (Real.pi / 2) ((-3 / 8 : ℂ) - Complex.I / 8))^[n] (z / 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      qrQuad_half_zero_example_conj, ih]

/-- Derivative identity under the scaling conjugacy $z \mapsto z / 4$:
$DH_{2, \pi/2, -3/8 - i/8}(z / 4) = DH_{1/2, 0, -3/2 - i/2}(z)$. -/
theorem fderiv_qrQuad_half_zero_example_conj (z : ℂ) :
    fderiv ℝ (qrQuad 2 (Real.pi / 2) ((-3 / 8 : ℂ) - Complex.I / 8)) (z / 4) =
      fderiv ℝ (qrQuad (1 / 2) 0 ((-3 / 2 : ℂ) - Complex.I / 2)) z := by
  let f := qrQuad (1 / 2) 0 ((-3 / 2 : ℂ) - Complex.I / 2)
  let g := qrQuad 2 (Real.pi / 2) ((-3 / 8 : ℂ) - Complex.I / 8)
  let S : ℂ →L[ℝ] ℂ := (4⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ
  have hS : ∀ w : ℂ, S w = w / 4 := fun w ↦ by simp [S, Complex.real_smul, div_eq_inv_mul]
  have hcomp : g ∘ S = S ∘ f := funext fun w ↦ by
    simp only [Function.comp_apply, hS]; exact (qrQuad_half_zero_example_conj w).symm
  have hfd_eq : fderiv ℝ (g ∘ S) z = fderiv ℝ (S ∘ f) z := by rw [hcomp]
  rw [fderiv_comp z ((contDiff_qrQuad _ _ _).differentiable (by simp) _) S.differentiableAt,
    fderiv_comp z S.differentiableAt ((contDiff_qrQuad _ _ _).differentiable (by simp) z),
    S.fderiv, S.fderiv] at hfd_eq
  ext v; have hv := DFunLike.congr_fun hfd_eq v
  simp only [ContinuousLinearMap.comp_apply, hS] at hv
  have hv' := congrArg ((4 : ℝ) • ·) hv
  rw [← ContinuousLinearMap.map_smul] at hv'
  have h4 : ∀ w : ℂ, (4 : ℝ) • (w / 4) = w := fun w ↦ by simp [Complex.real_smul]; ring
  rwa [h4, h4] at hv'

private def exampleHalfQuartic (x : ℝ) : ℝ := x ^ 4 - 6 * x ^ 3 + 3 * x ^ 2 + 8 * x - 7

private lemma norm_re_pm_I_im_sq (x y : ℝ) :
    ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 ∧
    ‖(x : ℂ) - Complex.I * (y : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]; simp [sq]

/-- Existence of the attracting fixed point $z_0 \approx -1.195 - 0.228i$ of
$H_{1/2, 0, -3/2 - i/2}$ (and conjugate attracting fixed point $z_0 / 4$ of
$H_{2, \pi/2, -3/8 - i/8}$) (`BF_greens.tex` lines 827–832). -/
theorem exists_attractingFixedPt_half_zero_example :
    ∃ z₀ : ℂ,
      z₀.re ∈ Set.Ioo (-6 / 5 : ℝ) (-119 / 100) ∧
      z₀.im ∈ Set.Ioo (-50 / 219 : ℝ) (-5 / 22) ∧
      IsAttractingFixedPt (1 / 2) ((-3 / 2 : ℂ) - Complex.I / 2) z₀ ∧
      (∀ lam : ℂ, jacCharPoly (1 / 2) z₀ lam = 0 → ‖lam‖ < 1) ∧
      qrQuad 2 (Real.pi / 2) ((-3 / 8 : ℂ) - Complex.I / 8) (z₀ / 4) = z₀ / 4 ∧
      fderiv ℝ (qrQuad 2 (Real.pi / 2) ((-3 / 8 : ℂ) - Complex.I / 8)) (z₀ / 4) =
        fderiv ℝ (qrQuad (1 / 2) 0 ((-3 / 2 : ℂ) - Complex.I / 2)) z₀ := by
  have hcont : Continuous exampleHalfQuartic := by unfold exampleHalfQuartic; fun_prop
  have hmem0 : (0 : ℝ) ∈ Set.Icc (exampleHalfQuartic (-119 / 100)) (exampleHalfQuartic (-6 / 5)) :=
    ⟨by unfold exampleHalfQuartic; norm_num, by unfold exampleHalfQuartic; norm_num⟩
  obtain ⟨x₀, hx₀_mem, hx₀_root⟩ := intermediate_value_Icc'
    (by norm_num : (-6 / 5 : ℝ) ≤ -119 / 100) hcont.continuousOn hmem0
  have hx₀_lt1 : -6 / 5 < x₀ := lt_of_le_of_ne hx₀_mem.1 (fun h ↦ by
    rw [← h] at hx₀_root; unfold exampleHalfQuartic at hx₀_root; norm_num at hx₀_root)
  have hx₀_lt2 : x₀ < -119 / 100 := lt_of_le_of_ne hx₀_mem.2 (fun h ↦ by
    rw [h] at hx₀_root; unfold exampleHalfQuartic at hx₀_root; norm_num at hx₀_root)
  have hden_pos : 0 < 2 * (1 - x₀) := by linarith
  let y₀ : ℝ := 1 / (2 * (x₀ - 1))
  let z₀ : ℂ := (x₀ : ℂ) + Complex.I * (y₀ : ℂ)
  have hz₀_re : z₀.re = x₀ := by simp [z₀]
  have hz₀_im : z₀.im = y₀ := by simp [z₀]
  have hy₀_eq_neg : y₀ = -(1 / (2 * (1 - x₀))) := by dsimp [y₀]; rw [← div_neg]; congr 1; ring
  have hy₀_lt1 : -50 / 219 < y₀ := by
    rw [hy₀_eq_neg, show (-50 / 219 : ℝ) = -(50 / 219) by norm_num, neg_lt_neg_iff,
      div_lt_div_iff₀ hden_pos (by norm_num)]; linarith
  have hy₀_lt2 : y₀ < -5 / 22 := by
    rw [hy₀_eq_neg, show (-5 / 22 : ℝ) = -(5 / 22) by norm_num, neg_lt_neg_iff,
      div_lt_div_iff₀ (by norm_num) hden_pos]; linarith
  have hxm1 : x₀ - 1 ≠ 0 := by linarith
  have hx₀_rel : (1 / 2 : ℝ) ^ 2 * x₀ ^ 2 - y₀ ^ 2 - 3 / 2 = x₀ := by
    have hq : x₀ ^ 4 - 6 * x₀ ^ 3 + 3 * x₀ ^ 2 + 8 * x₀ - 7 = 0 := hx₀_root
    dsimp [y₀]; field_simp [hxm1]; linear_combination hq
  have hy₀_rel : 2 * (1 / 2 : ℝ) * x₀ * y₀ - 1 / 2 = y₀ := by dsimp [y₀]; field_simp [hxm1]; ring
  have hc_re : ((-3 / 2 : ℂ) - Complex.I / 2).re = -3 / 2 := by simp
  have hc_im : ((-3 / 2 : ℂ) - Complex.I / 2).im = -1 / 2 := by simp; norm_num
  have hfix : qrQuad (1 / 2) 0 ((-3 / 2 : ℂ) - Complex.I / 2) z₀ = z₀ := by
    rw [Complex.ext_iff, qrQuad_zero_phase_re, qrQuad_zero_phase_im, hz₀_re, hz₀_im, hc_re, hc_im]
    exact ⟨by linarith, by linarith⟩
  have hx₀_sq_le : x₀ ^ 2 ≤ 36 / 25 := by nlinarith
  have hy₀_sq_ge : 25 / 484 ≤ y₀ ^ 2 := by nlinarith
  have hy₀_sq_le : y₀ ^ 2 ≤ 2500 / 47961 := by nlinarith
  have heig2_norm : ‖jacEig2 (1 / 2) z₀‖ < 1 := by
    have hd_eq : ((1 / 2 : ℝ) ^ 2 * z₀.re + (1 / 2) * z₀.re) ^ 2 -
        (4 * (1 / 2 : ℝ) ^ 3 * z₀.re ^ 2 + 4 * (1 / 2 : ℝ) * z₀.im ^ 2) < 0 := by
      rw [hz₀_re, hz₀_im]; linarith
    have hsq_lt : ‖jacEig2 (1 / 2) z₀‖ ^ 2 < 1 ^ 2 := by
      rw [jacEig2_def, ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr hd_eq) h))]
      set b := (1 / 2 : ℝ) ^ 2 * z₀.re + (1 / 2) * z₀.re
      set d := b ^ 2 - (4 * (1 / 2 : ℝ) ^ 3 * z₀.re ^ 2 + 4 * (1 / 2 : ℝ) * z₀.im ^ 2)
      have hsq_eq : b ^ 2 + Real.sqrt (-d) ^ 2 < 1 ^ 2 := by
        rw [Real.sq_sqrt (by linarith [hd_eq])]; dsimp only [d, b]; rw [hz₀_re, hz₀_im]; linarith
      split_ifs
      · linarith [(norm_re_pm_I_im_sq b (Real.sqrt (-d))).1]
      · linarith [(norm_re_pm_I_im_sq b (Real.sqrt (-d))).2]
    exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp hsq_lt
  refine ⟨z₀, by rw [hz₀_re]; exact ⟨hx₀_lt1, hx₀_lt2⟩, by rw [hz₀_im]; exact ⟨hy₀_lt1, hy₀_lt2⟩,
    ⟨hfix, norm_jacEig1_le_norm_jacEig2 (1 / 2) z₀, heig2_norm⟩,
    fun lam hlam ↦ by
      rcases (jacCharPoly_eq_zero_iff (1 / 2) z₀ lam).mp hlam with rfl | rfl
      · exact (norm_jacEig1_le_norm_jacEig2 (1 / 2) z₀).trans_lt heig2_norm
      · exact heig2_norm,
    by rw [← qrQuad_half_zero_example_conj, hfix], fderiv_qrQuad_half_zero_example_conj z₀⟩

private noncomputable def fHalfEx (z : ℂ) : ℂ :=
  qrQuad (1 / 2) 0 ((-3 / 2 : ℂ) - Complex.I / 2) z

private lemma norm_fHalfEx_ge (z : ℂ) : ‖z‖ ^ 2 / 4 - 2 ≤ ‖fHalfEx z‖ := by
  have hc : ‖(-3 / 2 : ℂ) - Complex.I / 2‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
  have hrev : ‖(stretchMap (1 / 2) 0 z) ^ 2‖ - ‖(-3 / 2 : ℂ) - Complex.I / 2‖ ≤ ‖fHalfEx z‖ := by
    have hsub := norm_sub_norm_le ((stretchMap (1 / 2) 0 z) ^ 2) (-((-3 / 2 : ℂ) - Complex.I / 2))
    rw [sub_neg_eq_add, norm_neg] at hsub
    simpa only [fHalfEx, qrQuad_apply, quadPoly_apply] using hsub
  rw [norm_pow] at hrev
  have hs := pow_le_pow_left₀ (by positivity) (norm_stretchMap_half_zero_bounds z).1 2; nlinarith

private lemma fHalfEx_escape_of_ge_ten {z : ℂ} (hz : 10 ≤ ‖z‖) (k : ℕ) :
    (2 : ℝ) ^ k * 10 ≤ ‖fHalfEx^[k] z‖ := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    have hk : 10 ≤ ‖fHalfEx^[k] z‖ :=
      le_trans (by have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num); linarith) ih
    have hstep := norm_fHalfEx_ge (fHalfEx^[k] z); rw [Function.iterate_succ_apply']
    have h2 : 2 * ‖fHalfEx^[k] z‖ ≤ ‖fHalfEx^[k] z‖ ^ 2 / 4 - 2 := by nlinarith
    have hpow : (2 : ℝ) ^ (k + 1) * 10 = 2 * ((2 : ℝ) ^ k * 10) := by ring
    linarith

private lemma fHalfEx_step_step {z : ℂ} {x₁ x₂ y₁ y₂ a₁ a₂ b₁ b₂ : ℝ}
    (hz : x₁ < z.re ∧ z.re < x₂ ∧ y₁ < z.im ∧ z.im < y₂)
    (ha₁ : ∀ x y : ℝ, x₁ < x → x < x₂ → y₁ < y → y < y₂ → a₁ < x ^ 2 / 4 - y ^ 2 - 3 / 2)
    (ha₂ : ∀ x y : ℝ, x₁ < x → x < x₂ → y₁ < y → y < y₂ → x ^ 2 / 4 - y ^ 2 - 3 / 2 < a₂)
    (hb₁ : ∀ x y : ℝ, x₁ < x → x < x₂ → y₁ < y → y < y₂ → b₁ < x * y - 1 / 2)
    (hb₂ : ∀ x y : ℝ, x₁ < x → x < x₂ → y₁ < y → y < y₂ → x * y - 1 / 2 < b₂) :
    a₁ < (fHalfEx z).re ∧ (fHalfEx z).re < a₂ ∧ b₁ < (fHalfEx z).im ∧ (fHalfEx z).im < b₂ := by
  have hc_re : ((-3 / 2 : ℂ) - Complex.I / 2).re = -3 / 2 := by simp
  have hc_im : ((-3 / 2 : ℂ) - Complex.I / 2).im = -1 / 2 := by simp; norm_num
  have hre : (fHalfEx z).re = z.re ^ 2 / 4 - z.im ^ 2 - 3 / 2 := by
    rw [fHalfEx, qrQuad_zero_phase_re, hc_re]; ring
  have him : (fHalfEx z).im = z.re * z.im - 1 / 2 := by
    rw [fHalfEx, qrQuad_zero_phase_im, hc_im]; ring
  rw [hre, him]; exact ⟨ha₁ _ _ hz.1 hz.2.1 hz.2.2.1 hz.2.2.2,
    ha₂ _ _ hz.1 hz.2.1 hz.2.2.1 hz.2.2.2, hb₁ _ _ hz.1 hz.2.1 hz.2.2.1 hz.2.2.2,
    hb₂ _ _ hz.1 hz.2.1 hz.2.2.1 hz.2.2.2⟩

private noncomputable def fHalfExOrbit (n : ℕ) : ℂ := fHalfEx^[n] 0

private lemma fHalfExOrbit_succ (n : ℕ) : fHalfExOrbit (n + 1) = fHalfEx (fHalfExOrbit n) :=
  Function.iterate_succ_apply' _ _ _

private lemma fHalfEx_orbit_zero_bounds :
    ((fHalfEx^[8] 0).re ∈ Set.Ioo (-11.2 : ℝ) (-6.7) ∧
      (fHalfEx^[8] 0).im ∈ Set.Ioo (-2.36 : ℝ) (-0.12)) ∧
    9.2 < ‖fHalfEx^[9] 0‖ ∧ 10 ≤ ‖fHalfEx^[10] 0‖ := by
  change ((fHalfExOrbit 8).re ∈ _ ∧ (fHalfExOrbit 8).im ∈ _) ∧
    9.2 < ‖fHalfExOrbit 9‖ ∧ 10 ≤ ‖fHalfExOrbit 10‖
  have hc_re : ((-3 / 2 : ℂ) - Complex.I / 2).re = -3 / 2 := by simp
  have hc_im : ((-3 / 2 : ℂ) - Complex.I / 2).im = -1 / 2 := by simp; norm_num
  have hstep : ∀ z : ℂ, (fHalfEx z).re = z.re ^ 2 / 4 - z.im ^ 2 - 3 / 2 ∧
      (fHalfEx z).im = z.re * z.im - 1 / 2 := fun z ↦ by
    rw [fHalfEx, qrQuad_zero_phase_re, qrQuad_zero_phase_im, hc_re, hc_im]; constructor <;> ring
  have h1 : fHalfExOrbit 1 = (-3 / 2 : ℂ) - Complex.I / 2 := by
    rw [fHalfExOrbit_succ 0, show fHalfExOrbit 0 = 0 by unfold fHalfExOrbit; rfl]
    apply Complex.ext <;> simp [(hstep 0).1, (hstep 0).2]; norm_num
  have h2 : fHalfExOrbit 2 = (-19 / 16 : ℂ) + (1 / 4 : ℂ) * Complex.I := by
    rw [fHalfExOrbit_succ 1, h1]; apply Complex.ext <;> simp [(hstep _).1, (hstep _).2] <;> norm_num
  have h3 : fHalfExOrbit 3 = (-1239 / 1024 : ℂ) - (51 / 64 : ℂ) * Complex.I := by
    rw [fHalfExOrbit_succ 2, h2]; apply Complex.ext <;> simp [(hstep _).1, (hstep _).2] <;> norm_num
  have h3_bounds : (-1.22 : ℝ) < (fHalfExOrbit 3).re ∧ (fHalfExOrbit 3).re < -1.20 ∧
      (-0.80 : ℝ) < (fHalfExOrbit 3).im ∧ (fHalfExOrbit 3).im < -0.79 := by rw [h3]; simp; norm_num
  have h4_bounds : (-1.78 : ℝ) < (fHalfExOrbit 4).re ∧ (fHalfExOrbit 4).re < -1.75 ∧
      (0.44 : ℝ) < (fHalfExOrbit 4).im ∧ (fHalfExOrbit 4).im < 0.48 := by
    rw [fHalfExOrbit_succ 3]; exact fHalfEx_step_step h3_bounds
      (fun _ _ hx1 hx2 hy1 hy2 ↦ by nlinarith only [hx1, hx2, hy1, hy2])
      (fun _ _ hx1 hx2 hy1 hy2 ↦ by nlinarith only [hx1, hx2, hy1, hy2])
      (fun _ _ hx1 hx2 hy1 hy2 ↦ by nlinarith only [hx1, hx2, hy1, hy2])
      (fun _ _ hx1 hx2 hy1 hy2 ↦ by nlinarith only [hx1, hx2, hy1, hy2])
  have h5_bounds : (-0.97 : ℝ) < (fHalfExOrbit 5).re ∧ (fHalfExOrbit 5).re < -0.89 ∧
      (-1.36 : ℝ) < (fHalfExOrbit 5).im ∧ (fHalfExOrbit 5).im < -1.27 := by
    rw [fHalfExOrbit_succ 4]; exact fHalfEx_step_step h4_bounds
      (fun _ _ hx1 hx2 hy1 hy2 ↦ by nlinarith only [hx1, hx2, hy1, hy2])
      (fun _ _ hx1 hx2 hy1 hy2 ↦ by nlinarith only [hx1, hx2, hy1, hy2])
      (fun _ _ hx1 hx2 hy1 hy2 ↦ by nlinarith only [hx1, hx2, hy1, hy2])
      (fun _ _ hx1 hx2 hy1 hy2 ↦ by nlinarith only [hx1, hx2, hy1, hy2])
  have h6_bounds : (-3.16 : ℝ) < (fHalfExOrbit 6).re ∧ (fHalfExOrbit 6).re < -2.87 ∧
      (0.63 : ℝ) < (fHalfExOrbit 6).im ∧ (fHalfExOrbit 6).im < 0.82 := by
    rw [fHalfExOrbit_succ 5]; exact fHalfEx_step_step h5_bounds
      (fun _ _ hx1 hx2 hy1 hy2 ↦ by nlinarith only [hx1, hx2, hy1, hy2])
      (fun _ _ hx1 hx2 hy1 hy2 ↦ by nlinarith only [hx1, hx2, hy1, hy2])
      (fun _ _ hx1 hx2 hy1 hy2 ↦ by nlinarith only [hx1, hx2, hy1, hy2])
      (fun _ _ hx1 hx2 hy1 hy2 ↦ by nlinarith only [hx1, hx2, hy1, hy2])
  have h7_bounds : (-0.12 : ℝ) < (fHalfExOrbit 7).re ∧ (fHalfExOrbit 7).re < 0.60 ∧
      (-3.10 : ℝ) < (fHalfExOrbit 7).im ∧ (fHalfExOrbit 7).im < -2.308 := by
    rw [fHalfExOrbit_succ 6]; exact fHalfEx_step_step h6_bounds
      (fun _ _ hx1 hx2 hy1 hy2 ↦ by nlinarith only [hx1, hx2, hy1, hy2])
      (fun _ _ hx1 hx2 hy1 hy2 ↦ by nlinarith only [hx1, hx2, hy1, hy2])
      (fun _ _ hx1 hx2 hy1 hy2 ↦ by nlinarith only [hx1, hx2, hy1, hy2])
      (fun _ _ hx1 hx2 hy1 hy2 ↦ by nlinarith only [hx1, hx2, hy1, hy2])
  have h8_bounds : (-11.2 : ℝ) < (fHalfExOrbit 8).re ∧ (fHalfExOrbit 8).re < -6.7 ∧
      (-2.36 : ℝ) < (fHalfExOrbit 8).im ∧ (fHalfExOrbit 8).im < -0.12 := by
    rw [fHalfExOrbit_succ 7]; exact fHalfEx_step_step h7_bounds
      (fun _ _ _ _ hy1 hy2 ↦ by nlinarith only [hy1, hy2])
      (fun _ _ hx1 hx2 _ hy2 ↦ by nlinarith only [hx1, hx2, hy2])
      (fun _ _ _ hx2 hy1 hy2 ↦ by nlinarith only [hx2, hy1, hy2])
      (fun _ _ hx1 _ hy1 hy2 ↦ by nlinarith only [hx1, hy1, hy2])
  have hn8 : 6.7 < ‖fHalfExOrbit 8‖ := by
    have hre := Complex.abs_re_le_norm (fHalfExOrbit 8)
    have habs : 6.7 < |(fHalfExOrbit 8).re| := by
      rw [abs_of_neg (by linarith [h8_bounds.2.1])]; linarith [h8_bounds.2.1]
    linarith
  have hn9 : 9.2 < ‖fHalfExOrbit 9‖ := by
    rw [fHalfExOrbit_succ 8]; have hg := norm_fHalfEx_ge (fHalfExOrbit 8)
    linarith [hn8, show (6.7 : ℝ) ^ 2 / 4 - 2 > 9.2 by norm_num,
      show (6.7 : ℝ) ^ 2 ≤ ‖fHalfExOrbit 8‖ ^ 2 by nlinarith only [hn8]]
  have hn10 : 10 ≤ ‖fHalfExOrbit 10‖ := by
    rw [fHalfExOrbit_succ 9]; have hg := norm_fHalfEx_ge (fHalfExOrbit 9)
    linarith [hn9, show (9.2 : ℝ) ^ 2 / 4 - 2 > 10 by norm_num,
      show (9.2 : ℝ) ^ 2 ≤ ‖fHalfExOrbit 9‖ ^ 2 by nlinarith only [hn9]]
  exact ⟨⟨⟨h8_bounds.1, h8_bounds.2.1⟩, ⟨h8_bounds.2.2.1, h8_bounds.2.2.2⟩⟩, hn9, hn10⟩

/-- **Theorem 1.4 (b) (escape of critical orbit)** (`\label{thm:examples}` (b)):
$-3/2 - i/2 \notin \mathcal{M}_{1/2, 0}$ and $-3/8 - i/8 \notin \mathcal{M}_{2, \pi/2}$. -/
theorem notMem_mandelbrotQR_half_zero_example :
    ((-3 / 2 : ℂ) - Complex.I / 2) ∉ mandelbrotQR (1 / 2) 0 := by
  rw [mem_mandelbrotQR_iff, mem_boundedOrbitSet_iff]; rintro ⟨M, _, hbound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (M / 10)
  have h1 := fHalfEx_escape_of_ge_ten fHalfEx_orbit_zero_bounds.2.2 k
  rw [← Function.iterate_add_apply] at h1
  have h2 : ‖fHalfEx^[k + 10] 0‖ ≤ M := hbound (k + 10)
  have hpow : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have h3 : M < (2 : ℝ) ^ k * 10 := by
    have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 10)).mp hk; nlinarith
  linarith

/-- Conjugate parameter escape $-3/8 - i/8 \notin \mathcal{M}_{2, \pi/2}$
(`BF_greens.tex` lines 827, 837). -/
theorem notMem_mandelbrotQR_two_pi_div_two_example :
    ((-3 / 8 : ℂ) - Complex.I / 8) ∉ mandelbrotQR 2 (Real.pi / 2) := by
  intro hmem; apply notMem_mandelbrotQR_half_zero_example
  rw [mem_mandelbrotQR_iff, mem_boundedOrbitSet_iff] at hmem ⊢; obtain ⟨M, _, hbound⟩ := hmem
  refine ⟨4 * M, by positivity, fun n ↦ ?_⟩
  have hconj := qrQuad_half_zero_example_iterate_conj 0 n; rw [zero_div] at hconj
  have hn : ‖(qrQuad (1 / 2) 0 ((-3 / 2 : ℂ) - Complex.I / 2))^[n] 0‖ / 4 =
      ‖(qrQuad 2 (Real.pi / 2) ((-3 / 8 : ℂ) - Complex.I / 8))^[n] 0‖ := by
    rw [← hconj, norm_div]; norm_num
  linarith [hbound n]

/-- Eighth-iterate comparison (`BF_greens.tex` `\eqref{eq:examples1}`, line 835): for the
attracting fixed point $z_0$ of $H_{1/2, 0, -3/2 - i/2}$, we have $H^8(z_0) = z_0 \ne
-8.875 - 1.193i$, whereas $H^8(0)$ has real part in $(-11.2, -6.7)$ and imaginary part in
$(-2.36, -0.12)$ (matching the numerical value $-8.875 - 1.193i$). -/
theorem iterate_eight_attractingFixedPt_vs_zero {z₀ : ℂ}
    (hfix : qrQuad (1 / 2) 0 ((-3 / 2 : ℂ) - Complex.I / 2) z₀ = z₀)
    (hre : z₀.re ∈ Set.Ioo (-6 / 5 : ℝ) (-119 / 100)) :
    let f := qrQuad (1 / 2) 0 ((-3 / 2 : ℂ) - Complex.I / 2)
    f^[8] z₀ = z₀ ∧
    f^[8] z₀ ≠ (-8.875 : ℂ) - 1.193 * Complex.I ∧
    (f^[8] 0).re ∈ Set.Ioo (-11.2 : ℝ) (-6.7) ∧
    (f^[8] 0).im ∈ Set.Ioo (-2.36 : ℝ) (-0.12) := by
  intro f; have h8z : f^[8] z₀ = z₀ := Function.IsFixedPt.iterate hfix 8
  refine ⟨h8z, fun heq ↦ ?_, fHalfEx_orbit_zero_bounds.1.1, fHalfEx_orbit_zero_bounds.1.2⟩
  rw [h8z] at heq; have hre_eq := congrArg Complex.re heq; simp at hre_eq; linarith [hre.1]

/-- **Theorem 1.4 (b)** (`\label{thm:examples}` (b)): Combined statement for
$H_{1/2, 0, -3/2 - i/2}$ and its linear conjugate $H_{2, \pi/2, -3/8 - i/8}$
($K = 2 > 1$, $\theta = \pi/2 \in (-\pi/2, \pi/2]$). -/
theorem theorem_1_4_b :
    (∃ z₀ : ℂ, IsAttractingFixedPt (1 / 2) ((-3 / 2 : ℂ) - Complex.I / 2) z₀ ∧
      qrQuad 2 (Real.pi / 2) ((-3 / 8 : ℂ) - Complex.I / 8) (z₀ / 4) = z₀ / 4 ∧
      fderiv ℝ (qrQuad 2 (Real.pi / 2) ((-3 / 8 : ℂ) - Complex.I / 8)) (z₀ / 4) =
        fderiv ℝ (qrQuad (1 / 2) 0 ((-3 / 2 : ℂ) - Complex.I / 2)) z₀) ∧
    ((-3 / 2 : ℂ) - Complex.I / 2) ∉ mandelbrotQR (1 / 2) 0 ∧
    ((-3 / 8 : ℂ) - Complex.I / 8) ∉ mandelbrotQR 2 (Real.pi / 2) := by
  obtain ⟨z₀, _, _, hatt, _, hfix, hfd⟩ := exists_attractingFixedPt_half_zero_example
  exact ⟨⟨z₀, hatt, hfix, hfd⟩, notMem_mandelbrotQR_half_zero_example,
    notMem_mandelbrotQR_two_pi_div_two_example⟩

/-! ### 3. Theorem 1.4 (c) (Part 1): Saddle Fixed Points for Every `(K, θ)` -/

/-- Saddle fixed point of $H_{K,\theta,c}$ for general phase $\theta \in \mathbb{R}$:
$H_{K,\theta,c}(z) = z$ and $DH_{K,\theta,c}(z)$ admits two $\mathbb{R}$-linearly independent
eigenvectors with real eigenvalues $\mu_1, \mu_2$ satisfying $|\mu_1| < 1 < |\mu_2|$. -/
@[expose] def IsSaddleFixedPtRot (K θ : ℝ) (c z : ℂ) : Prop :=
  qrQuad K θ c z = z ∧
    ∃ (e₁ e₂ : ℂ) (μ₁ μ₂ : ℝ),
      LinearIndependent ℝ ![e₁, e₂] ∧
      |μ₁| < 1 ∧ 1 < |μ₂| ∧
      fderiv ℝ (qrQuad K θ c) z e₁ = μ₁ • e₁ ∧
      fderiv ℝ (qrQuad K θ c) z e₂ = μ₂ • e₂

lemma isSaddleFixedPtRot_def (K θ : ℝ) (c z : ℂ) :
    IsSaddleFixedPtRot K θ c z =
      (qrQuad K θ c z = z ∧
        ∃ (e₁ e₂ : ℂ) (μ₁ μ₂ : ℝ),
          LinearIndependent ℝ ![e₁, e₂] ∧
          |μ₁| < 1 ∧ 1 < |μ₂| ∧
          fderiv ℝ (qrQuad K θ c) z e₁ = μ₁ • e₁ ∧
          fderiv ℝ (qrQuad K θ c) z e₂ = μ₂ • e₂) := rfl

private lemma fderiv_qrQuad_rot_apply (K θ : ℝ) (c z v : ℂ) :
    fderiv ℝ (qrQuad K θ c) z v =
      rot (2 * θ) (fderiv ℝ (qrQuad K 0 (rot (-2 * θ) c)) (rot (-θ) z) (rot (-θ) v)) := by
  let R2 : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ
      (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)))).restrictScalars ℝ
  let R1 : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ
      (Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)))).restrictScalars ℝ
  have hR2 : ∀ u : ℂ, R2 u = rot (2 * θ) u := fun u ↦ by simp [R2, rot_apply, mul_comm]
  have hR1 : ∀ u : ℂ, R1 u = rot (-θ) u := fun u ↦ by simp [R1, rot_apply, mul_comm]
  let g := qrQuad K 0 (rot (-2 * θ) c)
  have hg_diff : Differentiable ℝ g := (contDiff_qrQuad _ _ _).differentiable (by simp)
  have hcomp : qrQuad K θ c = fun w ↦ R2 (g (R1 w)) := by
    ext w; rw [hR2, hR1]
    change qrQuad K θ c w = rot (2 * θ) (qrQuad K 0 (rot (-2 * θ) c) (rot (-θ) w))
    rw [qrQuad_apply, quadPoly_apply, stretchMap_apply_eq_rot_conj, rot_sq,
      qrQuad_apply, quadPoly_apply]
    simp only [rot_apply, mul_add, ← mul_assoc, ← Complex.exp_add]
    have harg : Complex.I * ((2 * θ : ℝ) : ℂ) + Complex.I * ((-2 * θ : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [harg, Complex.exp_zero, one_mul]
  rw [hcomp]
  have h1 : HasFDerivAt (fun w ↦ g (R1 w)) ((fderiv ℝ g (R1 z)).comp R1) z :=
    (hg_diff (R1 z)).hasFDerivAt.comp z R1.hasFDerivAt
  have h2 : HasFDerivAt (fun w ↦ R2 (g (R1 w))) (R2.comp ((fderiv ℝ g (R1 z)).comp R1)) z :=
    R2.hasFDerivAt.comp z h1
  rw [h2.fderiv]; simp only [ContinuousLinearMap.comp_apply, hR2, hR1]; rfl

/-- **Theorem 1.4 (c) (existence of saddle fixed points for every `(K, θ)`)**
(`\label{thm:examples}` (c)): for every $K > 1$ and $\theta \in \mathbb{R}$, there exist
$c, z \in \mathbb{C}$ such that $z$ is a saddle fixed point of $H_{K,\theta,c}$ (with eigenvalues
$K^{-1/2} \in (0, 1)$ and $K^{1/2} > 1$). -/
theorem exists_saddle_fixedPt_forall {K : ℝ} (hK : 1 < K) (θ : ℝ) :
    ∃ (c z : ℂ), IsSaddleFixedPtRot K θ c z := by
  have hK0 : 0 < K := zero_lt_one.trans hK
  have hsk_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK0
  have hsk_gt1 : 1 < Real.sqrt K := (Real.lt_sqrt zero_le_one).mpr (by simpa using hK)
  have hsk_sq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK0.le
  let x₀ : ℝ := Real.cos θ / (2 * K * Real.sqrt K)
  let y₀ : ℝ := -Real.sin θ / (2 * Real.sqrt K)
  let w₀ : ℂ := (x₀ : ℂ) + Complex.I * (y₀ : ℂ)
  let z₀ : ℂ := rot θ w₀
  let c : ℂ := z₀ - (stretchMap K θ z₀) ^ 2
  have hfix : qrQuad K θ c z₀ = z₀ := by simp only [c, qrQuad_apply, quadPoly_apply]; ring
  have hw₀_eq : rot (-θ) z₀ = w₀ := rot_neg_rot θ w₀
  have hw₀_re : w₀.re = x₀ := by simp [w₀]
  have hw₀_im : w₀.im = y₀ := by simp [w₀]
  let e₁ : ℂ := rot θ Complex.I; let e₂ : ℂ := rot θ 1
  have hli : LinearIndependent ℝ ![e₁, e₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e₁, e₂] at hg
    have hg' := congrArg (rot (-θ)) hg
    have hlin_rot : ∀ (r : ℝ) (u : ℂ), rot (-θ) (r • u) = r • rot (-θ) u := fun r u ↦ by
      simp [rot_apply, Complex.real_smul]; ring
    rw [rot_apply, mul_add, ← rot_apply, ← rot_apply, hlin_rot, hlin_rot,
      rot_neg_rot, rot_neg_rot, rot_apply, mul_zero] at hg'
    intro i; fin_cases i
    · simpa [Complex.real_smul] using congrArg Complex.im hg'
    · simpa [Complex.real_smul] using congrArg Complex.re hg'
  have hrot_two_eq : ∀ u : ℂ, rot (2 * θ) u = rot θ (rot θ u) := fun u ↦ by
    rw [← rot_add, two_mul]
  have hexp_θ : rot θ 1 = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [rot_apply, mul_one, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  have hrot_mul1 : ∀ u : ℂ, rot θ u = rot θ 1 * u := fun u ↦ by simp [rot_apply]
  have heig1 : fderiv ℝ (qrQuad K θ c) z₀ e₁ = (Real.sqrt K)⁻¹ • e₁ := by
    rw [fderiv_qrQuad_rot_apply, hw₀_eq]
    have hre1 : rot (-θ) e₁ = (0 : ℝ) + Complex.I * (1 : ℝ) := by
      change rot (-θ) (rot θ Complex.I) = _; rw [rot_neg_rot]; simp
    rw [hre1, fderiv_qrQuad_zero_phase_coord, qrQuadZeroPhaseJac_def]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hw₀_re, hw₀_im, mul_zero, zero_add, mul_one]
    rw [hrot_two_eq]
    have hinner : rot θ (((-2 * y₀ : ℝ) : ℂ) + Complex.I * ((2 * K * x₀ : ℝ) : ℂ)) =
        ((Real.sqrt K)⁻¹ : ℝ) • Complex.I := by
      rw [hrot_mul1, hexp_θ]; apply Complex.ext
      · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.real_smul]
        dsimp [x₀, y₀]; field_simp [hK0.ne', hsk_pos.ne']; ring
      · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.real_smul]
        dsimp [x₀, y₀]; have hsc := Real.sin_sq_add_cos_sq θ
        field_simp [hK0.ne', hsk_pos.ne']; linear_combination hsc
    rw [hinner]; simp [e₁, rot_apply, Complex.real_smul]; ring
  have heig2 : fderiv ℝ (qrQuad K θ c) z₀ e₂ = (Real.sqrt K) • e₂ := by
    rw [fderiv_qrQuad_rot_apply, hw₀_eq]
    have hre2 : rot (-θ) e₂ = (1 : ℝ) + Complex.I * (0 : ℝ) := by
      change rot (-θ) (rot θ 1) = _; rw [rot_neg_rot]; simp
    rw [hre2, fderiv_qrQuad_zero_phase_coord, qrQuadZeroPhaseJac_def]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hw₀_re, hw₀_im, mul_one, mul_zero, add_zero]
    rw [hrot_two_eq]
    have hinner : rot θ (((2 * K ^ 2 * x₀ : ℝ) : ℂ) + Complex.I * ((2 * K * y₀ : ℝ) : ℂ)) =
        ((Real.sqrt K : ℝ) : ℂ) := by
      rw [hrot_mul1, hexp_θ]; apply Complex.ext
      · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        dsimp [x₀, y₀]; have hsc := Real.sin_sq_add_cos_sq θ
        field_simp [hK0.ne', hsk_pos.ne']; rw [hsk_sq]; linear_combination K * hsc
      · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        dsimp [x₀, y₀]; field_simp [hK0.ne', hsk_pos.ne']; ring
    rw [hinner]; simp [e₂, rot_apply, Complex.real_smul]; ring
  refine ⟨c, z₀, hfix, e₁, e₂, (Real.sqrt K)⁻¹, Real.sqrt K, hli, ?_, ?_, heig1, heig2⟩
  · rw [abs_of_pos (inv_pos.mpr hsk_pos)]; exact inv_lt_one_of_one_lt₀ hsk_gt1
  · rw [abs_of_pos hsk_pos]; exact hsk_gt1

/-! ### 4. Real-Slice Total Disconnectedness for $H_{5, 0, -0.1}$ -/

private noncomputable def fiveConjPoly (u : ℝ) : ℝ := u ^ 2 - 5 / 2

/-- Real-slice restriction and affine conjugacy of $H_{5, 0, -0.1}$ to $P_{-2.5}(u) = u^2 - 2.5$
(`BF_greens.tex` lines 861–863). -/
theorem qrQuad_five_real_conj :
    (∀ x : ℝ, qrQuad 5 0 (-1 / 10 : ℂ) (x : ℂ) = ((25 * x ^ 2 - 1 / 10 : ℝ) : ℂ)) ∧
    (∀ x : ℝ, 25 * (25 * x ^ 2 - 1 / 10) = (25 * x) ^ 2 - 5 / 2) ∧
    (∀ (x : ℝ) (n : ℕ),
      25 * ((fun t : ℝ ↦ 25 * t ^ 2 - 1 / 10)^[n] x) =
        (fun u : ℝ ↦ u ^ 2 - 5 / 2)^[n] (25 * x)) := by
  refine ⟨fun x ↦ ?_, fun x ↦ by ring, fun x n ↦ ?_⟩
  · have hc_re : (-1 / 10 : ℂ).re = -1 / 10 := by simp
    have hc_im : (-1 / 10 : ℂ).im = 0 := by simp
    apply Complex.ext
    · rw [qrQuad_zero_phase_re, hc_re]; simp [sq]; ring
    · rw [qrQuad_zero_phase_im, hc_im]; simp [sq]
  · induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; ring

private lemma fiveConjPoly_escape_of_gt {u : ℝ} (hu : 11 / 5 < |u|) (n : ℕ) :
    |u| + (n : ℝ) * (7 / 50) ≤ |fiveConjPoly^[n] u| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hge : 11 / 5 ≤ |fiveConjPoly^[n] u| := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) * (7 / 50) := by positivity
      linarith
    set w := fiveConjPoly^[n] u; have hw_sq : w ^ 2 = |w| ^ 2 := (sq_abs w).symm
    have hstep : |w| + 7 / 50 ≤ |fiveConjPoly w| := by
      rw [fiveConjPoly, abs_of_nonneg (by nlinarith : 0 ≤ w ^ 2 - 5 / 2)]
      have hfac : 0 ≤ (|w| - 11 / 5) * (|w| + 6 / 5) := mul_nonneg (by linarith) (by linarith)
      linarith [show (|w| - 11 / 5) * (|w| + 6 / 5) = |w| ^ 2 - |w| - 66 / 25 by ring]
    rw [Function.iterate_succ_apply']; push_cast; linarith

private lemma fiveConjPoly_abs_bounds {u : ℝ}
    (hu : ∃ M : ℝ, ∀ n : ℕ, |fiveConjPoly^[n] u| ≤ M) :
    27 / 50 < |u| ∧ |u| ≤ 11 / 5 := by
  obtain ⟨M, hM⟩ := hu
  have hub : |u| ≤ 11 / 5 := by
    by_contra hgt; push Not at hgt
    obtain ⟨n, hn⟩ := exists_nat_gt ((M - |u|) / (7 / 50))
    have h1 := fiveConjPoly_escape_of_gt hgt n; have h2 := hM n
    have h3 : M - |u| < (n : ℝ) * (7 / 50) :=
      (div_lt_iff₀ (by norm_num : (0 : ℝ) < 7 / 50)).mp hn
    linarith
  refine ⟨?_, hub⟩
  by_contra hle; push Not at hle
  have h1_le : |fiveConjPoly u| ≤ 11 / 5 := by
    by_contra hgt; push Not at hgt
    obtain ⟨n, hn⟩ := exists_nat_gt ((M - |fiveConjPoly u|) / (7 / 50))
    have h1 := fiveConjPoly_escape_of_gt hgt n
    have h2 : |fiveConjPoly^[n] (fiveConjPoly u)| ≤ M := by
      simpa only [← Function.iterate_succ_apply] using hM (n + 1)
    have h3 : M - |fiveConjPoly u| < (n : ℝ) * (7 / 50) :=
      (div_lt_iff₀ (by norm_num : (0 : ℝ) < 7 / 50)).mp hn
    linarith
  have husq : u ^ 2 ≤ (27 / 50) ^ 2 := by nlinarith [(abs_le.mp hle).1, (abs_le.mp hle).2]
  have hfu_neg : fiveConjPoly u < -11 / 5 := by unfold fiveConjPoly; linarith
  have habs_fu : 11 / 5 < |fiveConjPoly u| := by rw [abs_of_neg (by linarith)]; linarith
  linarith

private lemma fiveConjPoly_interval_expand {a b : ℝ} (hab : a ≤ b)
    (hsub : ∀ u ∈ Set.Icc a b, 27 / 50 < |u| ∧ |u| ≤ 11 / 5) :
    ∃ a' b' : ℝ, a' ≤ b' ∧ (27 / 25) * (b - a) ≤ b' - a' ∧
      Set.Icc a' b' ⊆ fiveConjPoly '' Set.Icc a b := by
  have hcont : Continuous fiveConjPoly := by unfold fiveConjPoly; fun_prop
  have ha := hsub a ⟨le_rfl, hab⟩; have hb := hsub b ⟨hab, le_rfl⟩
  by_cases ha_pos : 0 < a
  · have ha_gt : 27 / 50 < a := by simpa [abs_of_pos ha_pos] using ha.1
    have hb_gt : 27 / 50 < b := lt_of_lt_of_le ha_gt hab
    refine ⟨fiveConjPoly a, fiveConjPoly b, by unfold fiveConjPoly; nlinarith, ?_,
      intermediate_value_Icc hab hcont.continuousOn⟩
    have hdiff : fiveConjPoly b - fiveConjPoly a = (b + a) * (b - a) := by
      unfold fiveConjPoly; ring
    rw [hdiff]; nlinarith
  · push Not at ha_pos
    have ha_neg : a < -27 / 50 := by
      have habs : 27 / 50 < -a := by simpa [abs_of_nonpos ha_pos] using ha.1
      linarith
    have hb_neg : b < -27 / 50 := by
      by_cases hb_pos : 0 ≤ b
      · have h0' := (hsub 0 ⟨by linarith, hb_pos⟩).1; simp at h0'; linarith
      · push Not at hb_pos
        have habs : 27 / 50 < -b := by simpa [abs_of_neg hb_pos] using hb.1
        linarith
    refine ⟨fiveConjPoly b, fiveConjPoly a, by unfold fiveConjPoly; nlinarith, ?_,
      intermediate_value_Icc' hab hcont.continuousOn⟩
    have hdiff : fiveConjPoly a - fiveConjPoly b = (-a + -b) * (b - a) := by
      unfold fiveConjPoly; ring
    rw [hdiff]; nlinarith

/-- Total disconnectedness of $BO(H_{5, 0, -0.1}) \cap \mathbb{R}$ (`BF_greens.tex` line 863). -/
theorem isTotallyDisconnected_boundedOrbitSet_five_inter_real :
    IsTotallyDisconnected (boundedOrbitSet (qrQuad 5 0 (-1 / 10 : ℂ)) ∩ {z : ℂ | z.im = 0}) := by
  intro T hT_sub hT_conn z₁ hz₁ z₂ hz₂
  suffices hre_eq : z₁.re = z₂.re from Complex.ext hre_eq ((hT_sub hz₁).2.trans (hT_sub hz₂).2.symm)
  have hinterval : ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ Complex.re '' T → a = b := by
    intro a b hab hIcc
    let u₁ := 25 * a; let u₂ := 25 * b
    have hBO_orb : ∀ u ∈ Set.Icc u₁ u₂, ∃ M : ℝ, ∀ n : ℕ, |fiveConjPoly^[n] u| ≤ M := by
      intro u hu
      have hu_mem : u / 25 ∈ Set.Icc a b :=
        ⟨by dsimp [u₁] at hu; linarith [hu.1], by dsimp [u₂] at hu; linarith [hu.2]⟩
      obtain ⟨z, hzT, hzr⟩ := hIcc hu_mem
      obtain ⟨hzBO, hzim⟩ := hT_sub hzT
      have hzeq : z = (z.re : ℂ) := Complex.ext rfl hzim
      obtain ⟨M, _, hM⟩ := mem_boundedOrbitSet_iff.mp hzBO
      have horb : ∀ n : ℕ, (qrQuad 5 0 (-1 / 10 : ℂ))^[n] z =
          (((fun t : ℝ ↦ 25 * t ^ 2 - 1 / 10)^[n] z.re : ℝ) : ℂ) := fun n ↦ by
        induction n with
        | zero => rw [Function.iterate_zero_apply]; exact hzeq
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
            qrQuad_five_real_conj.1]
      refine ⟨25 * M, fun n ↦ ?_⟩
      have hconj := qrQuad_five_real_conj.2.2 z.re n
      change 25 * ((fun t : ℝ ↦ 25 * t ^ 2 - 1 / 10)^[n] z.re) =
        fiveConjPoly^[n] (25 * z.re) at hconj
      have hzr' : u = 25 * z.re := by linarith [hzr]
      rw [hzr', ← hconj, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
      have hn_norm := hM n; rw [horb n, Complex.norm_real, Real.norm_eq_abs] at hn_norm; linarith
    have hexp : ∀ n : ℕ, ∃ a_n b_n : ℝ, a_n ≤ b_n ∧ (27 / 25 : ℝ) ^ n * (u₂ - u₁) ≤ b_n - a_n ∧
        Set.Icc a_n b_n ⊆ fiveConjPoly^[n] '' Set.Icc u₁ u₂ := fun n ↦ by
      induction n with
      | zero => exact ⟨u₁, u₂, by dsimp [u₁, u₂]; linarith, by simp, by simp⟩
      | succ n ih =>
        obtain ⟨a_n, b_n, hab_n, hlen_n, hsub_n⟩ := ih
        obtain ⟨a', b', hab', hlen', hsub'⟩ := fiveConjPoly_interval_expand hab_n fun w hw ↦ by
          obtain ⟨u, hu, rfl⟩ := hsub_n hw; obtain ⟨M, hM⟩ := hBO_orb u hu
          exact fiveConjPoly_abs_bounds ⟨M, fun k ↦ by
            simpa only [← Function.iterate_add_apply] using hM (k + n)⟩
        refine ⟨a', b', hab', ?_, fun w hw ↦ ?_⟩
        · calc (27 / 25 : ℝ) ^ (n + 1) * (u₂ - u₁)
              = (27 / 25) * ((27 / 25 : ℝ) ^ n * (u₂ - u₁)) := by ring
            _ ≤ (27 / 25) * (b_n - a_n) := by nlinarith
            _ ≤ b' - a' := hlen'
        · obtain ⟨y, hy, rfl⟩ := hsub' hw; obtain ⟨u, hu, rfl⟩ := hsub_n hy
          exact ⟨u, hu, Function.iterate_succ_apply' fiveConjPoly n u⟩
    have hdiff_le : u₂ - u₁ ≤ 0 := by
      by_contra hpos; push Not at hpos
      obtain ⟨n, hn⟩ := exists_nat_gt ((22 / 5) / ((2 / 25) * (u₂ - u₁)))
      obtain ⟨a_n, b_n, hab_n, hlen_n, hsub_n⟩ := hexp n
      obtain ⟨u_a, hu_a, hfa⟩ := hsub_n ⟨le_rfl, hab_n⟩
      obtain ⟨u_b, hu_b, hfb⟩ := hsub_n ⟨hab_n, le_rfl⟩
      obtain ⟨M_a, hMa⟩ := hBO_orb u_a hu_a; obtain ⟨M_b, hMb⟩ := hBO_orb u_b hu_b
      have ha_bnd : |a_n| ≤ 11 / 5 := by
        rw [← hfa]; exact (fiveConjPoly_abs_bounds ⟨M_a, fun k ↦ by
          simpa only [← Function.iterate_add_apply] using hMa (k + n)⟩).2
      have hb_bnd : |b_n| ≤ 11 / 5 := by
        rw [← hfb]; exact (fiveConjPoly_abs_bounds ⟨M_b, fun k ↦ by
          simpa only [← Function.iterate_add_apply] using hMb (k + n)⟩).2
      have hbern : 1 + (n : ℝ) * (2 / 25) ≤ (27 / 25 : ℝ) ^ n := by
        have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 2 / 25) n
        norm_num at this ⊢; exact this
      have hn' := (div_lt_iff₀ (by positivity)).mp hn
      have h1 : 22 / 5 < (n : ℝ) * (2 / 25) * (u₂ - u₁) := by nlinarith
      nlinarith [(abs_le.mp ha_bnd).1, (abs_le.mp hb_bnd).2]
    dsimp [u₁, u₂] at hdiff_le; linarith
  have hre_conn := hT_conn.image Complex.re Complex.continuous_re.continuousOn
  rcases le_total z₁.re z₂.re with h12 | h21
  · exact hinterval z₁.re z₂.re h12
      (hre_conn.ordConnected.out (mem_image_of_mem _ hz₁) (mem_image_of_mem _ hz₂))
  · exact (hinterval z₂.re z₁.re h21
      (hre_conn.ordConnected.out (mem_image_of_mem _ hz₂) (mem_image_of_mem _ hz₁))).symm

end Papers.arxiv_2408_11256
