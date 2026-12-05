module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentino Smaldore, Corrado Zanella,
   Ferdinando Zullo, "New scattered linearized quadrinomials", arXiv:2402.14742,
   https://arxiv.org/abs/2402.14742, DOI: https://doi.org/10.1016/j.laa.2024.08.012. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.ScatteredLinearMap
public import PaperLib.FieldTheory.Finite.TraceAdjointEquiv
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Standing Definitions, Section 1 Preliminaries, and Lemma 2.1 (`arXiv:2402.14742`)

This module formalizes Section 1 and the foundational setup of Section 2 (through Lemma 2.1) of
Smaldore, Zanella, and Zullo, *"New scattered linearized quadrinomials"*
(`arXiv:2402.14742v1`).

## Main definitions and results

* `Papers.arxiv_2402_14742.frobeniusSubfield`, `Papers.arxiv_2402_14742.midField`,
  `Papers.arxiv_2402_14742.skewSubspace`, `Papers.arxiv_2402_14742.projMid`,
  `Papers.arxiv_2402_14742.projSkew`, `Papers.arxiv_2402_14742.pow_frobenius_pow_half`:
  $\mathbb{F}_{q^t}$, $W = \{x \in E : x^{q^t} + x = 0\}$, and explicit biquadratic projections.
* `Papers.arxiv_2402_14742.alphaMap`, `Papers.arxiv_2402_14742.betaMap`,
  `Papers.arxiv_2402_14742.quadrinomialMap`, `Papers.arxiv_2402_14742.adjointCompanionMap`,
  `Papers.arxiv_2402_14742.skewPowerSet`: $\alpha_\sigma$, $\beta_{m,\sigma}$,
  $\varphi_{m,\sigma}$, $\phi_\mu$, and $S_D$.
* `Papers.arxiv_2402_14742.IsPseudoregulusMap`,
  `Papers.arxiv_2402_14742.IsLunardonPolverinoMap`,
  `Papers.arxiv_2402_14742.knownQuadrinomialMap`, `Papers.arxiv_2402_14742.IsKnownFamilyIII`,
  `Papers.arxiv_2402_14742.IsKnownFamilyIIIA`, `Papers.arxiv_2402_14742.IsKnownFamilyIIIB`,
  `Papers.arxiv_2402_14742.IsPreviouslyKnownScattered`: previously known scattered families
  $(i)$, $(ii)$, and $(iii) = (iii\text{-}a) \cup (iii\text{-}b)$.
* `Papers.arxiv_2402_14742.isScattered_traceAdjoint_iff`,
  `Papers.arxiv_2402_14742.gammaLEquiv_isScattered_iff`: Section 1 invariance of scatteredness.
* **Lemma 2.1**: `mul_mem_skewSubspace_of_mem_midField`,
  `mul_mem_midField_of_mem_skewSubspace`, `isCompl_midField_skewSubspace`, `ker_alphaMap`,
  `range_alphaMap`, `ker_betaMap`, `ker_betaMap_eq_midField_iff`, `range_betaMap`,
  `range_betaMap_eq_skewSubspace_iff`, and `counterexample_lem_techn_range_betaMap`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2402_14742

/-! ### 1. Odd-Characteristic Finite Field Arithmetic Helpers -/

section OddCharArithmetic

private lemma finite_base (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E] : Finite F :=
  Finite.of_injective _ (algebraMap F E).injective

/-- If `ringChar F ≠ 2`, then `(2 : F) ≠ 0`. -/
theorem two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := by
  intro h2
  have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by norm_cast)
  have hle : ringChar F ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have h0 : ringChar F ≠ 0 := fun h0 ↦ by
    rw [h0] at hdvd; exact absurd (zero_dvd_iff.mp hdvd) (by decide)
  have h1 : ringChar F ≠ 1 := fun h1 ↦
    one_ne_zero (α := F) (by simpa using (ringChar.spec F 1).mpr (h1 ▸ dvd_rfl))
  omega

/-- In an algebra $E / F$ over a field $F$ with `ringChar F ≠ 2`, `(2 : E) ≠ 0`. -/
theorem two_ne_zero_ext {F E : Type*} [Field F] [Field E] [Algebra F E]
    (hchar : ringChar F ≠ 2) : (2 : E) ≠ 0 := by
  rw [← map_ofNat (algebraMap F E) 2]
  exact (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr
    (two_ne_zero_of_ringChar_ne_two hchar)

/-- In an algebra $E / F$ over a field $F$ with `ringChar F ≠ 2`, `(4 : E) ≠ 0`. -/
theorem four_ne_zero_ext {F E : Type*} [Field F] [Field E] [Algebra F E]
    (hchar : ringChar F ≠ 2) : (4 : E) ≠ 0 := by
  rw [show (4 : E) = 2 * 2 by norm_num]
  exact mul_ne_zero (two_ne_zero_ext (F := F) hchar) (two_ne_zero_ext (F := F) hchar)

/-- In a field extension $E / F$, `ringChar E = ringChar F`. -/
theorem ringChar_ext_eq (F E : Type*) [Field F] [Field E] [Algebra F E] :
    ringChar E = ringChar F := by
  refine Nat.dvd_antisymm ?_ ?_
  · exact (ringChar.spec E (ringChar F)).mp
      (by rw [← map_natCast (algebraMap F E), ringChar.Nat.cast_ringChar, map_zero])
  · refine (ringChar.spec F (ringChar E)).mp
      ((map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp ?_)
    rw [map_natCast, ringChar.Nat.cast_ringChar]

/-- Over a finite field $F$ (inside a finite extension $E / F$) with `ringChar F ≠ 2`,
`Nat.card F` is odd and at least $3$. -/
theorem odd_and_three_le_natCard {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (hchar : ringChar F ≠ 2) : Odd (Nat.card F) ∧ 3 ≤ Nat.card F := by
  let _ : Finite F := finite_base F E
  let _ : Fintype F := Fintype.ofFinite F
  set p := ringChar F
  have _ : CharP F p := ringChar.charP F
  have hp : p.Prime := CharP.char_is_prime F p
  obtain ⟨k, _, hcard⟩ := FiniteField.card F p
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rw [Nat.card_eq_fintype_card, hcard]
  exact ⟨(hp.odd_of_ne_two hchar).pow, le_trans hp3 (le_self_pow₀ (by omega) k.ne_zero)⟩

/-- If $\gcd(J, 2t) = 1$, then $J$ is odd. -/
theorem odd_of_coprime_two_mul {J t : ℕ} (hJ : Nat.Coprime J (2 * t)) : Odd J := by
  by_contra hnot
  rw [Nat.not_odd_iff_even] at hnot
  obtain ⟨k, rfl⟩ := hnot
  have hdvd : 2 ∣ Nat.gcd (k + k) (2 * t) := Nat.dvd_gcd ⟨k, by ring⟩ ⟨t, rfl⟩
  rw [hJ.gcd_eq_one] at hdvd
  omega

/-- When $[E : F] = 2t$ and $J$ is odd, $x^{|F|^{J t}} = x^{|F|^t}$ for every $x \in E$. -/
theorem pow_natCard_pow_mul_half {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {t J : ℕ} (hn : Module.finrank F E = 2 * t) (hJ : Odd J) (x : E) :
    x ^ (Nat.card F ^ (J * t)) = x ^ (Nat.card F ^ t) := by
  obtain ⟨k, rfl⟩ := hJ
  rw [FiniteField.pow_natCard_pow_mod_finrank (F := F) ((2 * k + 1) * t) x,
    FiniteField.pow_natCard_pow_mod_finrank (F := F) t x, hn,
    show (2 * k + 1) * t = t + 2 * t * k by ring, Nat.add_mul_mod_self_left]

/-- Variant of `pow_natCard_pow_mul_half` written with iterated power `(|F|^J)^t`. -/
theorem pow_frobenius_pow_half {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {t J : ℕ} (hn : Module.finrank F E = 2 * t) (hJ : Odd J) (x : E) :
    x ^ ((Nat.card F ^ J) ^ t) = x ^ (Nat.card F ^ t) := by
  rw [← pow_mul, pow_natCard_pow_mul_half hn hJ]

end OddCharArithmetic

/-! ### 2. Section 1 Bridges: Adjoint and $\mathrm{\Gamma L}_2(E)$ Invariance of Scatteredness -/

section SectionOneBridges

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

/-- **Trace-adjoint scatteredness invariance** (`main.tex`, line 195): $f^\top$ is scattered if
and only if $f$ is scattered. -/
theorem isScattered_traceAdjoint_iff (f : E →ₗ[F] E) :
    f.traceAdjoint.IsScattered ↔ f.IsScattered := by
  rw [LinearMap.isScattered_iff_ncard_linearSet_eq, LinearMap.isScattered_iff_ncard_linearSet_eq,
    LinearMap.linearSet_graph_traceAdjoint]

omit [Finite E] in
private lemma semilinearVecMap_smul_vec (M : Matrix (Fin 2) (Fin 2) E) (τ : RingAut E)
    (c : E) (v : E × E) :
    LinearMap.semilinearVecMap M τ (c • v) = τ c • LinearMap.semilinearVecMap M τ v := by
  ext <;> simp [LinearMap.semilinearVecMap_def, map_mul, mul_add, mul_left_comm]

private lemma ncard_linearSet_le_of_gammaLEquiv {f g : E →ₗ[F] E} (h : f.GammaLEquiv g) :
    (Projectivization.linearSet E (LinearMap.graph f)).ncard ≤
      (Projectivization.linearSet E (LinearMap.graph g)).ncard := by
  rw [LinearMap.gammaLEquiv_def] at h
  obtain ⟨M, τ, hfg⟩ := h
  have hbij := LinearMap.bijective_semilinearVecMap M τ
  have hne : ∀ {v : E × E}, v ≠ 0 → LinearMap.semilinearVecMap M.1 τ v ≠ 0 := fun hv h0 ↦
    hv (hbij.injective (h0.trans (LinearMap.semilinearVecMap_zero M.1 τ).symm))
  let Φ : ℙ E (E × E) → ℙ E (E × E) := fun P ↦
    Projectivization.lift (fun u : {v : E × E // v ≠ 0} ↦
      Projectivization.mk E (LinearMap.semilinearVecMap M.1 τ u.1) (hne u.2))
      (fun u w c hc ↦ by
        refine (Projectivization.mk_eq_mk_iff' E _ _ (hne u.2) (hne w.2)).mpr ⟨τ c, ?_⟩
        rw [← semilinearVecMap_smul_vec, ← hc]) P
  have hΦ_inj : Function.Injective Φ := by
    intro P Q hPQ
    induction P using Projectivization.ind with | h u hu =>
    induction Q using Projectivization.ind with | h w hw =>
    change Projectivization.mk E (LinearMap.semilinearVecMap M.1 τ u) (hne hu) =
      Projectivization.mk E (LinearMap.semilinearVecMap M.1 τ w) (hne hw) at hPQ
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' E _ _ (hne hu) (hne hw)).mp hPQ
    refine (Projectivization.mk_eq_mk_iff' E u w hu hw).mpr ⟨τ.symm c, ?_⟩
    exact hbij.injective (by rw [semilinearVecMap_smul_vec, τ.apply_symm_apply, hc])
  have hmaps : Φ '' Projectivization.linearSet E (LinearMap.graph f) ⊆
      Projectivization.linearSet E (LinearMap.graph g) := by
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨u, hu_mem, hu_ne, rfl⟩ := Projectivization.mem_linearSet_iff.mp hP
    refine Projectivization.mem_linearSet_iff.mpr
      ⟨LinearMap.semilinearVecMap M.1 τ u, ?_, hne hu_ne, rfl⟩
    change LinearMap.semilinearVecMap M.1 τ u ∈ (LinearMap.graph g : Set (E × E))
    rw [← hfg]; exact ⟨u, hu_mem, rfl⟩
  calc (Projectivization.linearSet E (LinearMap.graph f)).ncard
      = (Φ '' Projectivization.linearSet E (LinearMap.graph f)).ncard :=
        (Set.ncard_image_of_injective _ hΦ_inj).symm
    _ ≤ (Projectivization.linearSet E (LinearMap.graph g)).ncard :=
        Set.ncard_le_ncard hmaps (Set.toFinite _)

/-- **$\mathrm{\Gamma L}_2(E)$-invariance of projective linear-set cardinality** (`main.tex`,
lines 203–206). -/
theorem gammaLEquiv_ncard_linearSet_eq {f g : E →ₗ[F] E} (h : f.GammaLEquiv g) :
    (Projectivization.linearSet E (LinearMap.graph f)).ncard =
      (Projectivization.linearSet E (LinearMap.graph g)).ncard :=
  le_antisymm (ncard_linearSet_le_of_gammaLEquiv h) (ncard_linearSet_le_of_gammaLEquiv h.symm)

/-- **$\mathrm{\Gamma L}_2(E)$-invariance of scatteredness** (`main.tex`, lines 186, 203–206). -/
theorem gammaLEquiv_isScattered_iff {f g : E →ₗ[F] E} (h : f.GammaLEquiv g) :
    f.IsScattered ↔ g.IsScattered := by
  rw [LinearMap.isScattered_iff_ncard_linearSet_eq, LinearMap.isScattered_iff_ncard_linearSet_eq,
    gammaLEquiv_ncard_linearSet_eq h]

end SectionOneBridges

/-! ### 3. Standing Biquadratic Substructures $\mathbb{F}_{q^t}$ and $W$ -/

section BiquadraticSubstructures

/-- The $d$-th Frobenius-power intermediate field $\{x \in E : x^{|F|^d} = x\}$ over a finite
extension $E / F$ (deriving `Finite F` from `Finite E`). -/
noncomputable def frobeniusSubfield (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E]
    (d : ℕ) : IntermediateField F E :=
  let _ : Finite F := finite_base F E
  IntermediateField.frobeniusPow F E d

/-- Definitional bridge between `frobeniusSubfield` and `IntermediateField.frobeniusPow`. -/
theorem frobeniusSubfield_eq_frobeniusPow (F E : Type*) [Field F] [Finite F] [Field E]
    [Algebra F E] [Finite E] (d : ℕ) :
    frobeniusSubfield F E d = IntermediateField.frobeniusPow F E d := by rfl

/-- Membership in `frobeniusSubfield F E d` holds iff $x^{|F|^d} = x$. -/
@[simp, grind =]
theorem mem_frobeniusSubfield {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {d : ℕ} {x : E} : x ∈ frobeniusSubfield F E d ↔ x ^ (Nat.card F ^ d) = x := by
  let _ : Finite F := finite_base F E
  exact IntermediateField.mem_frobeniusPow

/-- The middle subfield $\mathbb{F}_{q^t} = \{x \in E : x^{|F|^t} = x\}$ of $E / F$. -/
noncomputable def midField (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E]
    (t : ℕ) : IntermediateField F E :=
  frobeniusSubfield F E t

/-- Definitional unfolding of `midField`. -/
theorem midField_def (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E] (t : ℕ) :
    midField F E t = frobeniusSubfield F E t := by rfl

/-- Membership in `midField F E t` holds iff $x^{|F|^t} = x$. -/
@[simp, grind =]
theorem mem_midField {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {t : ℕ} {x : E} : x ∈ midField F E t ↔ x ^ (Nat.card F ^ t) = x :=
  mem_frobeniusSubfield

/-- When $[E : F] = 2t$, `Module.finrank F (midField F E t) = t`. -/
theorem finrank_midField {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {t : ℕ} (hn : Module.finrank F E = 2 * t) :
    Module.finrank F (midField F E t) = t := by
  let _ : Finite F := finite_base F E
  exact IntermediateField.finrank_frobeniusPow_of_dvd (hn ▸ dvd_mul_left t 2)

/-- When $[E : F] = 2t$, `Nat.card (midField F E t) = Nat.card F ^ t`. -/
theorem natCard_midField {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {t : ℕ} (hn : Module.finrank F E = 2 * t) :
    Nat.card (midField F E t) = Nat.card F ^ t := by
  let _ : Finite F := finite_base F E
  exact IntermediateField.natCard_frobeniusPow_of_dvd (hn ▸ dvd_mul_left t 2)

/-- The anti-fixed $F$-subspace $W = \{x \in E : x^{|F|^t} + x = 0\}$ (`main.tex`, line 235). -/
noncomputable def skewSubspace (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E]
    (t : ℕ) : Submodule F E :=
  LinearMap.ker (FiniteField.frobeniusIterLinearMap F E t + LinearMap.id)

/-- Definitional unfolding of `skewSubspace`. -/
theorem skewSubspace_def (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E] (t : ℕ) :
    skewSubspace F E t =
      LinearMap.ker (FiniteField.frobeniusIterLinearMap F E t + LinearMap.id) := by rfl

/-- Membership in `skewSubspace F E t` holds iff $x^{|F|^t} + x = 0$. -/
@[simp, grind =]
theorem mem_skewSubspace {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {t : ℕ} {x : E} : x ∈ skewSubspace F E t ↔ x ^ (Nat.card F ^ t) + x = 0 := by
  simp [skewSubspace_def, LinearMap.mem_ker]

/-- Equivalent characterization $x \in W \iff x^{|F|^t} = -x$. -/
theorem mem_skewSubspace_iff_pow_eq_neg {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {t : ℕ} {x : E} :
    x ∈ skewSubspace F E t ↔ x ^ (Nat.card F ^ t) = -x := by
  rw [mem_skewSubspace, add_eq_zero_iff_eq_neg]

/-- For every $x \in W$, $x^{-1} \in W$ (`main.tex`, line 237). -/
theorem inv_mem_skewSubspace {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {t : ℕ} {x : E} (hx : x ∈ skewSubspace F E t) : x⁻¹ ∈ skewSubspace F E t := by
  rw [mem_skewSubspace_iff_pow_eq_neg] at hx ⊢
  rw [inv_pow, hx, inv_neg]

/-- For every $x \in W$ and $k \in \mathbb{N}$, $x^{|F|^k} \in W$ (`main.tex`, line 237). -/
theorem pow_natCard_pow_mem_skewSubspace {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {t : ℕ} {x : E} (hx : x ∈ skewSubspace F E t) (k : ℕ) :
    x ^ (Nat.card F ^ k) ∈ skewSubspace F E t := by
  let _ : Finite F := finite_base F E
  rw [mem_skewSubspace] at hx ⊢
  have hadd := map_add (FiniteField.frobeniusIterLinearMap F E k) (x ^ (Nat.card F ^ t)) x
  simp only [FiniteField.frobeniusIterLinearMap_apply] at hadd
  rw [← pow_mul, mul_comm (Nat.card F ^ k), pow_mul, ← hadd, hx,
    zero_pow (pow_ne_zero _ Nat.card_pos.ne')]

end BiquadraticSubstructures

/-! ### 4. Linearized Endomorphisms $\alpha_\sigma$, $\beta_{m,\sigma}$, $\varphi_{m,\sigma}$,
$\phi_\mu$, Skew Power Sets, and Previously Known Families -/

section LinearizedFamilies

variable (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E]

/-- The $F$-linear endomorphism $\alpha_\sigma(x) = x^{\sigma^{t-1}} + x^{\sigma^{2t-1}}$ with
$\sigma = |F|^J$ (`main.tex`, line 233). -/
noncomputable def alphaMap (t J : ℕ) : E →ₗ[F] E :=
  FiniteField.frobeniusIterLinearMap F E (J * (t - 1)) +
    FiniteField.frobeniusIterLinearMap F E (J * (2 * t - 1))

/-- Definitional unfolding of `alphaMap`. -/
theorem alphaMap_def (t J : ℕ) : alphaMap F E t J =
    FiniteField.frobeniusIterLinearMap F E (J * (t - 1)) +
      FiniteField.frobeniusIterLinearMap F E (J * (2 * t - 1)) := by rfl

/-- The $F$-linear endomorphism $\beta_{m,\sigma}(x) = m(x^\sigma - x^{\sigma^{t+1}})$ with
$\sigma = |F|^J$ (`main.tex`, line 233). -/
noncomputable def betaMap (t J : ℕ) (m : E) : E →ₗ[F] E :=
  m • (FiniteField.frobeniusIterLinearMap F E J -
    FiniteField.frobeniusIterLinearMap F E (J * (t + 1)))

/-- Definitional unfolding of `betaMap`. -/
theorem betaMap_def (t J : ℕ) (m : E) : betaMap F E t J m =
    m • (FiniteField.frobeniusIterLinearMap F E J -
      FiniteField.frobeniusIterLinearMap F E (J * (t + 1))) := by rfl

/-- The target linearized quadrinomial
$\varphi_{m,\sigma}(x) = x^{\sigma^{t-1}} + x^{\sigma^{2t-1}} + m(x^\sigma - x^{\sigma^{t+1}})$
(`main.tex`, lines 210, 271). The case $\sigma = q$ ($\varphi_{m,q}$) is
`quadrinomialMap F E t 1 m`. -/
noncomputable def quadrinomialMap (t J : ℕ) (m : E) : E →ₗ[F] E :=
  alphaMap F E t J + betaMap F E t J m

/-- Definitional unfolding of `quadrinomialMap`. -/
theorem quadrinomialMap_def (t J : ℕ) (m : E) :
    quadrinomialMap F E t J m = alphaMap F E t J + betaMap F E t J m := by rfl

/-- The companion linearized quadrinomial
$\phi_\mu(x) = x^q + x^{q^{t+1}} + \mu(x^{q^{2t-1}} - x^{q^{t-1}})$ (`main.tex`, line 788),
which equals $\varphi_{m,q}^\top$ at $\mu = m^{q^{t-1}}$. -/
noncomputable def adjointCompanionMap (t : ℕ) (μ : E) : E →ₗ[F] E :=
  FiniteField.frobeniusIterLinearMap F E 1 +
    FiniteField.frobeniusIterLinearMap F E (t + 1) +
    μ • (FiniteField.frobeniusIterLinearMap F E (2 * t - 1) -
      FiniteField.frobeniusIterLinearMap F E (t - 1))

/-- Definitional unfolding of `adjointCompanionMap`. -/
theorem adjointCompanionMap_def (t : ℕ) (μ : E) : adjointCompanionMap F E t μ =
    FiniteField.frobeniusIterLinearMap F E 1 +
      FiniteField.frobeniusIterLinearMap F E (t + 1) +
      μ • (FiniteField.frobeniusIterLinearMap F E (2 * t - 1) -
        FiniteField.frobeniusIterLinearMap F E (t - 1)) := by rfl

/-- The skew power set $S_D = \{w^D : w \in W \setminus \{0\}\}$ (`main.tex`, lines 446, 504). -/
def skewPowerSet (t D : ℕ) : Set E :=
  {x : E | ∃ w ∈ skewSubspace F E t, w ≠ 0 ∧ w ^ D = x}

/-- Definitional unfolding of `skewPowerSet`. -/
theorem skewPowerSet_def (t D : ℕ) :
    skewPowerSet F E t D = {x : E | ∃ w ∈ skewSubspace F E t, w ≠ 0 ∧ w ^ D = x} := by rfl

/-- Family $(i)$ of previously known scattered linearized polynomials: **pseudoregulus type**
$X^{q^s}$ with $\gcd(s, n) = 1$ (`main.tex`, line 174). -/
def IsPseudoregulusMap (f : E →ₗ[F] E) : Prop :=
  ∃ s : ℕ, Nat.Coprime s (Module.finrank F E) ∧ f = FiniteField.pseudoregulusLinearMap F E s

/-- Definitional unfolding of `IsPseudoregulusMap`. -/
theorem isPseudoregulusMap_def (f : E →ₗ[F] E) : IsPseudoregulusMap F E f =
    (∃ s : ℕ, Nat.Coprime s (Module.finrank F E) ∧
      f = FiniteField.pseudoregulusLinearMap F E s) := by rfl

/-- Family $(ii)$ of previously known scattered linearized polynomials: **Lunardon–Polverino type**
$X^{q^{n - s}} + \delta X^{q^s}$ with $\gcd(s, n) = 1$ and $\mathrm{N}_{E/F}(\delta) \notin \{0,1\}$
(`main.tex`, line 175). -/
def IsLunardonPolverinoMap (f : E →ₗ[F] E) : Prop :=
  ∃ (s : ℕ) (δ : E), Nat.Coprime s (Module.finrank F E) ∧ δ ≠ 0 ∧ Algebra.norm F δ ≠ 1 ∧
    f = FiniteField.lunardonPolverinoLinearMap F E s δ

/-- Definitional unfolding of `IsLunardonPolverinoMap`. -/
theorem isLunardonPolverinoMap_def (f : E →ₗ[F] E) : IsLunardonPolverinoMap F E f =
    (∃ (s : ℕ) (δ : E), Nat.Coprime s (Module.finrank F E) ∧ δ ≠ 0 ∧ Algebra.norm F δ ≠ 1 ∧
      f = FiniteField.lunardonPolverinoLinearMap F E s δ) := by rfl

/-- The previously known scattered quadrinomial family $(iii)$ (`main.tex`, line 176):
$\psi_{s,h}(x) = x^{q^s} + x^{q^{s(t-1)}} + h^{1+q^s} x^{q^{s(t+1)}} +
h^{1 - q^{s(2t-1)}} x^{q^{s(2t-1)}}$. -/
noncomputable def knownQuadrinomialMap (t s : ℕ) (h : E) : E →ₗ[F] E :=
  FiniteField.frobeniusIterLinearMap F E s +
    FiniteField.frobeniusIterLinearMap F E (s * (t - 1)) +
    (h ^ (1 + Nat.card F ^ s)) • FiniteField.frobeniusIterLinearMap F E (s * (t + 1)) +
    (h * (h ^ (Nat.card F ^ (s * (2 * t - 1))))⁻¹) •
      FiniteField.frobeniusIterLinearMap F E (s * (2 * t - 1))

/-- Definitional unfolding of `knownQuadrinomialMap`. -/
theorem knownQuadrinomialMap_def (t s : ℕ) (h : E) : knownQuadrinomialMap F E t s h =
    FiniteField.frobeniusIterLinearMap F E s +
      FiniteField.frobeniusIterLinearMap F E (s * (t - 1)) +
      (h ^ (1 + Nat.card F ^ s)) • FiniteField.frobeniusIterLinearMap F E (s * (t + 1)) +
      (h * (h ^ (Nat.card F ^ (s * (2 * t - 1))))⁻¹) •
        FiniteField.frobeniusIterLinearMap F E (s * (2 * t - 1)) := by rfl

/-- Family $(iii)$ of previously known scattered linearized polynomials (`main.tex`, line 176):
$q$ odd, $[E : F] = 2t$, $\gcd(s, 2t) = 1$, $h^{q^t + 1} = -1$, and $f = \psi_{s,h}$. -/
def IsKnownFamilyIII (t : ℕ) (f : E →ₗ[F] E) : Prop :=
  ringChar F ≠ 2 ∧ Module.finrank F E = 2 * t ∧
    ∃ (s : ℕ) (h : E), Nat.Coprime s (2 * t) ∧ h ^ (Nat.card F ^ t + 1) = -1 ∧
      f = knownQuadrinomialMap F E t s h

/-- Subfamily $(iii\text{-}a)$ (`main.tex`, line 178): $\psi_{s,h}$ with
$h \in \mathbb{F}_{q^t}$. -/
def IsKnownFamilyIIIA (t : ℕ) (f : E →ₗ[F] E) : Prop :=
  ringChar F ≠ 2 ∧ Module.finrank F E = 2 * t ∧
    ∃ (s : ℕ) (h : E), Nat.Coprime s (2 * t) ∧ h ^ (Nat.card F ^ t + 1) = -1 ∧
      h ∈ midField F E t ∧ f = knownQuadrinomialMap F E t s h

/-- Subfamily $(iii\text{-}b)$ (`main.tex`, line 178): $\psi_{s,h}$ with
$h \notin \mathbb{F}_{q^t}$. -/
def IsKnownFamilyIIIB (t : ℕ) (f : E →ₗ[F] E) : Prop :=
  ringChar F ≠ 2 ∧ Module.finrank F E = 2 * t ∧
    ∃ (s : ℕ) (h : E), Nat.Coprime s (2 * t) ∧ h ^ (Nat.card F ^ t + 1) = -1 ∧
      h ∉ midField F E t ∧ f = knownQuadrinomialMap F E t s h

/-- Union of the three previously known families $(i)$, $(ii)$, $(iii)$ (`main.tex`,
lines 172–178). -/
def IsPreviouslyKnownScattered (t : ℕ) (f : E →ₗ[F] E) : Prop :=
  IsPseudoregulusMap F E f ∨ IsLunardonPolverinoMap F E f ∨ IsKnownFamilyIII F E t f

/-- Definitional unfolding of `IsPreviouslyKnownScattered`. -/
theorem isPreviouslyKnownScattered_def (t : ℕ) (f : E →ₗ[F] E) :
    IsPreviouslyKnownScattered F E t f =
      (IsPseudoregulusMap F E f ∨ IsLunardonPolverinoMap F E f ∨
        IsKnownFamilyIII F E t f) := by rfl

variable {F E}

/-- Pointwise evaluation of `alphaMap`. -/
@[simp, grind =]
theorem alphaMap_apply (t J : ℕ) (x : E) : alphaMap F E t J x =
    x ^ (Nat.card F ^ (J * (t - 1))) + x ^ (Nat.card F ^ (J * (2 * t - 1))) := by
  simp [alphaMap_def]

/-- Pointwise evaluation of `betaMap`. -/
@[simp, grind =]
theorem betaMap_apply (t J : ℕ) (m x : E) : betaMap F E t J m x =
    m * (x ^ (Nat.card F ^ J) - x ^ (Nat.card F ^ (J * (t + 1)))) := by
  simp [betaMap_def, smul_eq_mul]

/-- Pointwise evaluation of `quadrinomialMap`. -/
@[simp, grind =]
theorem quadrinomialMap_apply (t J : ℕ) (m x : E) : quadrinomialMap F E t J m x =
    (x ^ (Nat.card F ^ (J * (t - 1))) + x ^ (Nat.card F ^ (J * (2 * t - 1)))) +
      m * (x ^ (Nat.card F ^ J) - x ^ (Nat.card F ^ (J * (t + 1)))) := by
  simp [quadrinomialMap_def]

/-- Pointwise evaluation of `adjointCompanionMap`. -/
@[simp, grind =]
theorem adjointCompanionMap_apply (t : ℕ) (μ x : E) : adjointCompanionMap F E t μ x =
    (x ^ (Nat.card F ^ 1) + x ^ (Nat.card F ^ (t + 1))) +
      μ * (x ^ (Nat.card F ^ (2 * t - 1)) - x ^ (Nat.card F ^ (t - 1))) := by
  simp [adjointCompanionMap_def, smul_eq_mul]

/-- Membership characterization for `skewPowerSet`. -/
@[simp, grind =]
theorem mem_skewPowerSet {t D : ℕ} {x : E} :
    x ∈ skewPowerSet F E t D ↔ ∃ w ∈ skewSubspace F E t, w ≠ 0 ∧ w ^ D = x := by rfl

/-- Pointwise evaluation of `knownQuadrinomialMap`. -/
@[simp, grind =]
theorem knownQuadrinomialMap_apply (t s : ℕ) (h x : E) : knownQuadrinomialMap F E t s h x =
    x ^ (Nat.card F ^ s) + x ^ (Nat.card F ^ (s * (t - 1))) +
      h ^ (1 + Nat.card F ^ s) * x ^ (Nat.card F ^ (s * (t + 1))) +
      h * (h ^ (Nat.card F ^ (s * (2 * t - 1))))⁻¹ * x ^ (Nat.card F ^ (s * (2 * t - 1))) := by
  simp [knownQuadrinomialMap_def, smul_eq_mul]

/-- Every pseudoregulus map is scattered. -/
theorem IsPseudoregulusMap.isScattered {f : E →ₗ[F] E} (hf : IsPseudoregulusMap F E f) :
    f.IsScattered := by
  obtain ⟨s, hs, rfl⟩ := hf; exact FiniteField.isScattered_pseudoregulusLinearMap hs

/-- Every Lunardon–Polverino map is scattered. -/
theorem IsLunardonPolverinoMap.isScattered {f : E →ₗ[F] E} (hf : IsLunardonPolverinoMap F E f) :
    f.IsScattered := by
  obtain ⟨s, δ, hs, hδ0, hδ1, rfl⟩ := hf
  exact FiniteField.isScattered_lunardonPolverinoLinearMap hs hδ0 hδ1

omit [Field F] [Algebra F E] [Finite E] in
/-- Any $h \in E$ satisfying $h^{|F|^t + 1} = -1$ is nonzero, and the fourth coefficient of
`knownQuadrinomialMap` equals the integer power $h^{1 - |F|^{s(2t-1)}}$. -/
theorem ne_zero_and_zpow_of_pow_add_one_eq_neg_one {t : ℕ} {h : E}
    (hh : h ^ (Nat.card F ^ t + 1) = -1) (k : ℕ) :
    h ≠ 0 ∧ h * (h ^ k)⁻¹ = h ^ ((1 : ℤ) - (k : ℤ)) := by
  have hh0 : h ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (Nat.succ_ne_zero _)] at hh; exact one_ne_zero (neg_eq_zero.mp hh.symm)
  exact ⟨hh0, by rw [zpow_sub₀ hh0, zpow_one, zpow_natCast, div_eq_mul_inv]⟩

/-- Family $(iii)$ splits as $(iii\text{-}a) \vee (iii\text{-}b)$ (`main.tex`, line 178). -/
theorem isKnownFamilyIII_iff_or (t : ℕ) (f : E →ₗ[F] E) :
    IsKnownFamilyIII F E t f ↔ IsKnownFamilyIIIA F E t f ∨ IsKnownFamilyIIIB F E t f := by
  refine ⟨fun ⟨hc, hn, s, h, hs, hh, hf⟩ ↦ ?_, ?_⟩
  · by_cases hmem : h ∈ midField F E t
    · exact Or.inl ⟨hc, hn, s, h, hs, hh, hmem, hf⟩
    · exact Or.inr ⟨hc, hn, s, h, hs, hh, hmem, hf⟩
  · rintro (⟨hc, hn, s, h, hs, hh, _, hf⟩ | ⟨hc, hn, s, h, hs, hh, _, hf⟩) <;>
      exact ⟨hc, hn, s, h, hs, hh, hf⟩

end LinearizedFamilies

/-! ### 5. Lemma 2.1: Biquadratic Decomposition and $\alpha_\sigma$,
$\beta_{m,\sigma}$ Kernels/Images -/

/-- Explicit $F$-linear projection $x \mapsto 2^{-1}(x + x^{|F|^t})$ onto $\mathbb{F}_{q^t}$. -/
noncomputable def projMid (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E]
    (t : ℕ) : E →ₗ[F] E :=
  (2 : E)⁻¹ • (LinearMap.id + FiniteField.frobeniusIterLinearMap F E t)

/-- Definitional unfolding of `projMid`. -/
theorem projMid_def (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E] (t : ℕ) :
    projMid F E t =
      (2 : E)⁻¹ • (LinearMap.id + FiniteField.frobeniusIterLinearMap F E t) := by rfl

/-- Explicit $F$-linear projection $x \mapsto 2^{-1}(x - x^{|F|^t})$ onto $W$. -/
noncomputable def projSkew (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E]
    (t : ℕ) : E →ₗ[F] E :=
  (2 : E)⁻¹ • (LinearMap.id - FiniteField.frobeniusIterLinearMap F E t)

/-- Definitional unfolding of `projSkew`. -/
theorem projSkew_def (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E] (t : ℕ) :
    projSkew F E t =
      (2 : E)⁻¹ • (LinearMap.id - FiniteField.frobeniusIterLinearMap F E t) := by rfl

section LemmaTechn

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

/-- Pointwise evaluation of `projMid`. -/
@[simp, grind =]
theorem projMid_apply (t : ℕ) (x : E) :
    projMid F E t x = (2 : E)⁻¹ * (x + x ^ (Nat.card F ^ t)) := by
  simp only [projMid_def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    FiniteField.frobeniusIterLinearMap_apply, smul_eq_mul]

/-- Pointwise evaluation of `projSkew`. -/
@[simp, grind =]
theorem projSkew_apply (t : ℕ) (x : E) :
    projSkew F E t x = (2 : E)⁻¹ * (x - x ^ (Nat.card F ^ t)) := by
  simp only [projSkew_def, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    FiniteField.frobeniusIterLinearMap_apply, smul_eq_mul]

/-- **Lemma 2.1(1)** (`\label{lem:techn}`, `main.tex`, line 243): if $A \in \mathbb{F}_{q^t}$ and
$B \in W$, then $A B \in W$. -/
theorem mul_mem_skewSubspace_of_mem_midField {t : ℕ} {A B : E}
    (hA : A ∈ midField F E t) (hB : B ∈ skewSubspace F E t) :
    A * B ∈ skewSubspace F E t := by
  rw [mem_midField] at hA; rw [mem_skewSubspace_iff_pow_eq_neg] at hB ⊢
  rw [mul_pow, hA, hB, mul_neg]

/-- **Lemma 2.1(2)** (`\label{lem:techn}`, `main.tex`, line 244): if $A, B \in W$, then
$A B \in \mathbb{F}_{q^t}$. -/
theorem mul_mem_midField_of_mem_skewSubspace {t : ℕ} {A B : E}
    (hA : A ∈ skewSubspace F E t) (hB : B ∈ skewSubspace F E t) :
    A * B ∈ midField F E t := by
  rw [mem_skewSubspace_iff_pow_eq_neg] at hA hB
  rw [mem_midField, mul_pow, hA, hB, neg_mul_neg]

/-- For `ringChar F ≠ 2`, `projMid F E t x + projSkew F E t x = x`. -/
theorem projMid_add_projSkew (hchar : ringChar F ≠ 2) (t : ℕ) (x : E) :
    projMid F E t x + projSkew F E t x = x := by
  have h2 : (2 : E) ≠ 0 := two_ne_zero_ext (F := F) hchar
  rw [projMid_apply, projSkew_apply,
    show (2 : E)⁻¹ * (x + x ^ (Nat.card F ^ t)) + (2 : E)⁻¹ * (x - x ^ (Nat.card F ^ t)) =
      (2 : E)⁻¹ * (2 * x) by ring, inv_mul_cancel_left₀ h2]

private lemma two_inv_pow_natCard_pow (t : ℕ) :
    ((2 : E)⁻¹) ^ (Nat.card F ^ t) = (2 : E)⁻¹ := by
  have h2 : (2 : E) ^ (Nat.card F ^ t) = 2 := by
    rw [← map_ofNat (algebraMap F E) 2, ← mem_frobeniusSubfield (F := F) (E := E) (d := t)]
    exact (frobeniusSubfield F E t).algebraMap_mem 2
  rw [inv_pow, h2]

private lemma pow_twice_mid {t : ℕ} (hn : Module.finrank F E = 2 * t) (x : E) :
    (x ^ (Nat.card F ^ t)) ^ (Nat.card F ^ t) = x := by
  rw [← pow_mul, ← pow_add, show t + t = 2 * t by ring, ← hn,
    FiniteField.pow_natCard_pow_mod_finrank, Nat.mod_self, pow_zero, pow_one]

/-- When $[E : F] = 2t$, `projMid F E t x ∈ midField F E t`. -/
theorem projMid_mem_midField {t : ℕ} (hn : Module.finrank F E = 2 * t) (x : E) :
    projMid F E t x ∈ midField F E t := by
  rw [mem_midField, projMid_apply]
  have hadd := map_add (FiniteField.frobeniusIterLinearMap F E t) x (x ^ (Nat.card F ^ t))
  simp only [FiniteField.frobeniusIterLinearMap_apply] at hadd
  rw [mul_pow, two_inv_pow_natCard_pow (F := F) t, hadd, pow_twice_mid hn,
    add_comm (x ^ (Nat.card F ^ t))]

/-- When $[E : F] = 2t$, `projSkew F E t x ∈ skewSubspace F E t`. -/
theorem projSkew_mem_skewSubspace {t : ℕ} (hn : Module.finrank F E = 2 * t) (x : E) :
    projSkew F E t x ∈ skewSubspace F E t := by
  rw [mem_skewSubspace_iff_pow_eq_neg, projSkew_apply]
  have hsub := map_sub (FiniteField.frobeniusIterLinearMap F E t) x (x ^ (Nat.card F ^ t))
  simp only [FiniteField.frobeniusIterLinearMap_apply] at hsub
  rw [mul_pow, two_inv_pow_natCard_pow (F := F) t, hsub, pow_twice_mid hn]; ring

/-- **Lemma 2.1(3)** (`\label{lem:techn}`, `main.tex`, line 245): $\mathbb{F}_{q^{2t}} =
\mathbb{F}_{q^t} \oplus W$ as $F$-subspaces. -/
theorem isCompl_midField_skewSubspace (hchar : ringChar F ≠ 2) {t : ℕ}
    (hn : Module.finrank F E = 2 * t) :
    IsCompl (midField F E t).toSubmodule (skewSubspace F E t) := by
  have h2 : (2 : E) ≠ 0 := two_ne_zero_ext (F := F) hchar
  refine ⟨disjoint_iff.mpr (Submodule.eq_bot_iff _ |>.mpr fun x ⟨hx1, hx2⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · change x ∈ midField F E t at hx1
    change x ∈ skewSubspace F E t at hx2
    rw [mem_midField] at hx1; rw [mem_skewSubspace, hx1, ← two_mul] at hx2
    exact (mul_eq_zero.mp hx2).resolve_left h2
  · rw [← projMid_add_projSkew hchar t x]
    exact Submodule.add_mem_sup (projMid_mem_midField hn x) (projSkew_mem_skewSubspace hn x)

/-- Unique decomposition of $x \in E$ into $\mathbb{F}_{q^t} \oplus W$ components. -/
theorem eq_projMid_and_projSkew_of_mem (hchar : ringChar F ≠ 2) {t : ℕ}
    {x x₁ x₂ : E} (hx₁ : x₁ ∈ midField F E t) (hx₂ : x₂ ∈ skewSubspace F E t)
    (hx : x = x₁ + x₂) : x₁ = projMid F E t x ∧ x₂ = projSkew F E t x := by
  have h2 : (2 : E) ≠ 0 := two_ne_zero_ext (F := F) hchar
  have hpow : x ^ (Nat.card F ^ t) = x₁ - x₂ := by
    have hadd := map_add (FiniteField.frobeniusIterLinearMap F E t) x₁ x₂
    simp only [FiniteField.frobeniusIterLinearMap_apply] at hadd
    rw [hx, hadd, mem_midField.mp hx₁, mem_skewSubspace_iff_pow_eq_neg.mp hx₂, sub_eq_add_neg]
  exact ⟨by rw [projMid_apply, hpow, hx, show x₁ + x₂ + (x₁ - x₂) = 2 * x₁ by ring,
      inv_mul_cancel_left₀ h2],
    by rw [projSkew_apply, hpow, hx, show x₁ + x₂ - (x₁ - x₂) = 2 * x₂ by ring,
      inv_mul_cancel_left₀ h2]⟩

/-- Over a degree-$2t$ extension in odd characteristic, $\dim_F(W) = t$ and $|W| = |F|^t$. -/
theorem finrank_and_natCard_skewSubspace (hchar : ringChar F ≠ 2) {t : ℕ}
    (hn : Module.finrank F E = 2 * t) :
    Module.finrank F (skewSubspace F E t) = t ∧
      Nat.card (skewSubspace F E t) = Nat.card F ^ t := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hc := isCompl_midField_skewSubspace hchar hn
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (midField F E t).toSubmodule
    (skewSubspace F E t)
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, add_zero, hn] at hsum
  have hmid : Module.finrank F (midField F E t).toSubmodule = t := finrank_midField hn
  have hW : Module.finrank F (skewSubspace F E t) = t := by omega
  exact ⟨hW, by rw [Module.natCard_eq_pow_finrank (K := F) (V := skewSubspace F E t), hW]⟩

/-- When $t \ge 1$, $[E : F] = 2t$, and `ringChar F ≠ 2`, $W$ contains a nonzero element $w_0$,
and $W = \mathbb{F}_{q^t} \cdot w_0$ (`main.tex`, line 236). -/
theorem exists_skewSubspace_basis_elem (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 1 ≤ t)
    (hn : Module.finrank F E = 2 * t) :
    ∃ w₀ ∈ skewSubspace F E t, w₀ ≠ 0 ∧
      ∀ x : E, x ∈ skewSubspace F E t ↔ ∃ a ∈ midField F E t, x = a * w₀ := by
  have hdim := (finrank_and_natCard_skewSubspace hchar hn).1
  have hne_bot : skewSubspace F E t ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hdim; omega
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ : ∃ w₀ ∈ skewSubspace F E t, w₀ ≠ 0 := by
    by_contra! hall; exact hne_bot ((Submodule.eq_bot_iff _).mpr hall)
  refine ⟨w₀, hw₀_mem, hw₀_ne, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · exact ⟨x * w₀⁻¹, mul_mem_midField_of_mem_skewSubspace hx (inv_mem_skewSubspace hw₀_mem),
      by rw [inv_mul_cancel_right₀ hw₀_ne]⟩
  · rintro ⟨a, ha, rfl⟩; exact mul_mem_skewSubspace_of_mem_midField ha hw₀_mem

/-- Rewriting $\alpha_\sigma(x)$ as $u + u^{|F|^t}$ where $u = x^{|F|^{J(t-1)}}$. -/
theorem alphaMap_eq_add_pow_mid {t J : ℕ} (ht : 1 ≤ t) (hn : Module.finrank F E = 2 * t)
    (hJ : Odd J) (x : E) :
    alphaMap F E t J x =
      x ^ (Nat.card F ^ (J * (t - 1))) +
        (x ^ (Nat.card F ^ (J * (t - 1)))) ^ (Nat.card F ^ t) := by
  have hexp : J * (2 * t - 1) = J * (t - 1) + J * t := by
    rw [← mul_add, show 2 * t - 1 = (t - 1) + t by omega]
  rw [alphaMap_apply, hexp, pow_add (Nat.card F), pow_mul x,
    pow_natCard_pow_mul_half hn hJ]

/-- Rewriting $\beta_{m,\sigma}(x)$ as $m(v - v^{|F|^t})$ where $v = x^{|F|^J}$. -/
theorem betaMap_eq_mul_sub_pow_mid {t J : ℕ} (hn : Module.finrank F E = 2 * t)
    (hJ : Odd J) (m x : E) :
    betaMap F E t J m x =
      m * (x ^ (Nat.card F ^ J) - (x ^ (Nat.card F ^ J)) ^ (Nat.card F ^ t)) := by
  rw [betaMap_apply, show J * (t + 1) = J + J * t by ring, pow_add (Nat.card F), pow_mul x,
    pow_natCard_pow_mul_half hn hJ]

/-- Action of $\alpha_\sigma$ on $\mathbb{F}_{q^t}$: $\alpha_\sigma(x) = 2 x^{\sigma^{t-1}}$. -/
theorem alphaMap_apply_of_mem_midField {t J : ℕ} (ht : 1 ≤ t) (hn : Module.finrank F E = 2 * t)
    (hJ : Odd J) {x : E} (hx : x ∈ midField F E t) :
    alphaMap F E t J x = 2 * x ^ (Nat.card F ^ (J * (t - 1))) := by
  have hu : (x ^ (Nat.card F ^ (J * (t - 1)))) ^ (Nat.card F ^ t) =
      x ^ (Nat.card F ^ (J * (t - 1))) := by
    rw [← pow_mul x, mul_comm _ (Nat.card F ^ t), pow_mul x, mem_midField.mp hx]
  rw [alphaMap_eq_add_pow_mid ht hn hJ, hu, two_mul]

/-- Action of $\alpha_\sigma$ on $W$: $\alpha_\sigma(x) = 0$. -/
theorem alphaMap_apply_of_mem_skewSubspace {t J : ℕ} (ht : 1 ≤ t)
    (hn : Module.finrank F E = 2 * t) (hJ : Odd J) {x : E} (hx : x ∈ skewSubspace F E t) :
    alphaMap F E t J x = 0 := by
  rw [alphaMap_eq_add_pow_mid ht hn hJ,
    mem_skewSubspace_iff_pow_eq_neg.mp (pow_natCard_pow_mem_skewSubspace hx (J * (t - 1))),
    add_neg_cancel]

/-- Action of $\beta_{m,\sigma}$ on $\mathbb{F}_{q^t}$: $\beta_{m,\sigma}(x) = 0$. -/
theorem betaMap_apply_of_mem_midField {t J : ℕ} (hn : Module.finrank F E = 2 * t)
    (hJ : Odd J) (m : E) {x : E} (hx : x ∈ midField F E t) :
    betaMap F E t J m x = 0 := by
  have hv : (x ^ (Nat.card F ^ J)) ^ (Nat.card F ^ t) = x ^ (Nat.card F ^ J) := by
    rw [← pow_mul x, mul_comm _ (Nat.card F ^ t), pow_mul x, mem_midField.mp hx]
  rw [betaMap_eq_mul_sub_pow_mid hn hJ, hv, sub_self, mul_zero]

/-- Action of $\beta_{m,\sigma}$ on $W$: $\beta_{m,\sigma}(x) = 2 m x^\sigma$. -/
theorem betaMap_apply_of_mem_skewSubspace {t J : ℕ} (hn : Module.finrank F E = 2 * t)
    (hJ : Odd J) (m : E) {x : E} (hx : x ∈ skewSubspace F E t) :
    betaMap F E t J m x = 2 * m * x ^ (Nat.card F ^ J) := by
  rw [betaMap_eq_mul_sub_pow_mid hn hJ,
    mem_skewSubspace_iff_pow_eq_neg.mp (pow_natCard_pow_mem_skewSubspace hx J)]; ring

/-- Action of $\varphi_{m,\sigma}$ on $x_1 + x_2 \in \mathbb{F}_{q^t} \oplus W$:
$\varphi_{m,\sigma}(x_1 + x_2) = 2 x_1^{\sigma^{t-1}} + 2 m x_2^\sigma$ (`main.tex`, lines 280,
320). -/
theorem quadrinomialMap_add_decomp {t J : ℕ} (ht : 1 ≤ t) (hn : Module.finrank F E = 2 * t)
    (hJ : Odd J) (m : E) {x₁ x₂ : E} (hx₁ : x₁ ∈ midField F E t)
    (hx₂ : x₂ ∈ skewSubspace F E t) :
    quadrinomialMap F E t J m (x₁ + x₂) =
      2 * x₁ ^ (Nat.card F ^ (J * (t - 1))) + 2 * m * x₂ ^ (Nat.card F ^ J) := by
  rw [quadrinomialMap_def, LinearMap.add_apply, map_add, map_add,
    alphaMap_apply_of_mem_midField ht hn hJ hx₁, alphaMap_apply_of_mem_skewSubspace ht hn hJ hx₂,
    betaMap_apply_of_mem_midField hn hJ m hx₁, betaMap_apply_of_mem_skewSubspace hn hJ m hx₂,
    add_zero, zero_add]

private lemma frobeniusIter_bijective (k : ℕ) :
    Function.Bijective (FiniteField.frobeniusIterLinearMap F E k) := by
  have hinj : Function.Injective (FiniteField.frobeniusIterLinearMap F E k) := by
    rw [injective_iff_map_eq_zero]; intro x hx
    rw [FiniteField.frobeniusIterLinearMap_apply] at hx
    exact eq_zero_of_pow_eq_zero hx
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- **Lemma 2.1(4)** (`\label{lem:techn}`, `main.tex`, line 246): $\ker(\alpha_\sigma) = W$. -/
theorem ker_alphaMap {t J : ℕ} (ht : 1 ≤ t) (hn : Module.finrank F E = 2 * t)
    (hJ : Nat.Coprime J (2 * t)) :
    LinearMap.ker (alphaMap F E t J) = skewSubspace F E t := by
  have hJo : Odd J := odd_of_coprime_two_mul hJ
  ext x; rw [LinearMap.mem_ker, alphaMap_eq_add_pow_mid ht hn hJo, add_comm]
  refine ⟨fun hu ↦ ?_, fun hx ↦
    mem_skewSubspace.mp (pow_natCard_pow_mem_skewSubspace hx (J * (t - 1)))⟩
  have hmap : (x ^ (Nat.card F ^ t) + x) ^ (Nat.card F ^ (J * (t - 1))) = 0 := by
    have h := map_add (FiniteField.frobeniusIterLinearMap F E (J * (t - 1)))
      (x ^ (Nat.card F ^ t)) x
    simp only [FiniteField.frobeniusIterLinearMap_apply] at h
    rwa [h, ← pow_mul x, mul_comm (Nat.card F ^ t), pow_mul x]
  exact mem_skewSubspace.mpr (eq_zero_of_pow_eq_zero hmap)

/-- **Lemma 2.1(5)** (`\label{lem:techn}`, `main.tex`, line 247):
$\mathrm{Im}(\alpha_\sigma) = \mathbb{F}_{q^t}$. -/
theorem range_alphaMap (hchar : ringChar F ≠ 2) {t J : ℕ} (ht : 1 ≤ t)
    (hn : Module.finrank F E = 2 * t) (hJ : Nat.Coprime J (2 * t)) :
    LinearMap.range (alphaMap F E t J) = (midField F E t).toSubmodule := by
  have hJo : Odd J := odd_of_coprime_two_mul hJ
  have h2 : (2 : E) ≠ 0 := two_ne_zero_ext (F := F) hchar
  ext y; rw [LinearMap.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ?_⟩
  · subst hx; change alphaMap F E t J x ∈ midField F E t
    rw [alphaMap_eq_add_pow_mid ht hn hJo]
    have hmul := (midField F E t).mul_mem ((midField F E t).algebraMap_mem 2)
      (projMid_mem_midField (F := F) hn (x ^ (Nat.card F ^ (J * (t - 1)))))
    rwa [projMid_apply, map_ofNat (algebraMap F E) 2, mul_inv_cancel_left₀ h2] at hmul
  · obtain ⟨x₀, hx₀⟩ := (frobeniusIter_bijective (F := F) (E := E) (J * (t - 1))).surjective y
    rw [FiniteField.frobeniusIterLinearMap_apply] at hx₀
    have hx₀_mid : x₀ ∈ midField F E t := by
      rw [mem_midField]
      refine (frobeniusIter_bijective (F := F) (E := E) (J * (t - 1))).injective ?_
      simp only [FiniteField.frobeniusIterLinearMap_apply, ← pow_mul x₀,
        mul_comm (Nat.card F ^ t), pow_mul x₀, hx₀]
      exact mem_midField.mp hy
    refine ⟨(2 : E)⁻¹ * x₀, ?_⟩
    have hmem : (2 : E)⁻¹ * x₀ ∈ midField F E t :=
      (midField F E t).mul_mem ((midField F E t).inv_mem
        (map_ofNat (algebraMap F E) 2 ▸ (midField F E t).algebraMap_mem 2)) hx₀_mid
    rw [alphaMap_apply_of_mem_midField ht hn hJo hmem, mul_pow,
      two_inv_pow_natCard_pow (F := F) (J * (t - 1)), ← mul_assoc, mul_inv_cancel₀ h2, one_mul,
      hx₀]

/-- **Lemma 2.1(6), sharp `iff` repair** (`\label{lem:techn}`, `main.tex`, line 248):
$\ker(\beta_{m,\sigma}) = \mathbb{F}_{q^t}$ holds if and only if $m \ne 0$. -/
theorem ker_betaMap_eq_midField_iff {t J : ℕ} (ht : 1 ≤ t) (hn : Module.finrank F E = 2 * t)
    (hJ : Nat.Coprime J (2 * t)) {m : E} :
    LinearMap.ker (betaMap F E t J m) = (midField F E t).toSubmodule ↔ m ≠ 0 := by
  have hJo : Odd J := odd_of_coprime_two_mul hJ
  refine ⟨fun hker hm0 ↦ ?_, fun hm0 ↦ ?_⟩
  · subst hm0
    have hzero : betaMap F E t J (0 : E) = 0 := by ext x; simp
    rw [hzero, LinearMap.ker_zero] at hker
    have hdim := congrArg (fun S : Submodule F E ↦ Module.finrank F S) hker
    have hmid : Module.finrank F (midField F E t).toSubmodule = t := finrank_midField hn
    rw [finrank_top, hn, hmid] at hdim; omega
  · ext x
    rw [LinearMap.mem_ker, betaMap_eq_mul_sub_pow_mid hn hJo, mul_eq_zero, or_iff_right hm0,
      sub_eq_zero]
    change x ^ (Nat.card F ^ J) = (x ^ (Nat.card F ^ J)) ^ (Nat.card F ^ t) ↔ x ∈ midField F E t
    rw [mem_midField, ← pow_mul x, mul_comm (Nat.card F ^ J), pow_mul x, eq_comm]
    exact ⟨fun h ↦ (frobeniusIter_bijective (F := F) (E := E) J).injective (by simpa using h),
      fun h ↦ congrArg (· ^ (Nat.card F ^ J)) h⟩

/-- **Lemma 2.1(6)** (`\label{lem:techn}`, `main.tex`, line 248) under $m \ne 0$. -/
theorem ker_betaMap {t J : ℕ} (ht : 1 ≤ t) (hn : Module.finrank F E = 2 * t)
    (hJ : Nat.Coprime J (2 * t)) {m : E} (hm0 : m ≠ 0) :
    LinearMap.ker (betaMap F E t J m) = (midField F E t).toSubmodule :=
  (ker_betaMap_eq_midField_iff ht hn hJ).mpr hm0

/-- Exact image formula $\mathrm{Im}(\beta_{m,\sigma}) = m \cdot W$ for arbitrary $m \in E$. -/
theorem range_betaMap_eq_map_mulLeft (hchar : ringChar F ≠ 2) {t J : ℕ}
    (hn : Module.finrank F E = 2 * t) (hJ : Nat.Coprime J (2 * t)) (m : E) :
    LinearMap.range (betaMap F E t J m) =
      (skewSubspace F E t).map (LinearMap.mulLeft F m) := by
  have hJo : Odd J := odd_of_coprime_two_mul hJ
  have h2 : (2 : E) ≠ 0 := two_ne_zero_ext (F := F) hchar
  ext y; simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.mulLeft_apply]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨w, hw, hmw⟩ ↦ ?_⟩
  · subst hx; rw [betaMap_eq_mul_sub_pow_mid hn hJo]
    refine ⟨x ^ (Nat.card F ^ J) - (x ^ (Nat.card F ^ J)) ^ (Nat.card F ^ t), ?_, rfl⟩
    have hsmul := (skewSubspace F E t).smul_mem (2 : F)
      (projSkew_mem_skewSubspace (F := F) hn (x ^ (Nat.card F ^ J)))
    rwa [projSkew_apply, Algebra.smul_def, map_ofNat (algebraMap F E) 2,
      mul_inv_cancel_left₀ h2] at hsmul
  · subst hmw
    obtain ⟨x₀, hx₀⟩ := (frobeniusIter_bijective (F := F) (E := E) J).surjective ((2 : E)⁻¹ * w)
    rw [FiniteField.frobeniusIterLinearMap_apply] at hx₀
    refine ⟨x₀, ?_⟩
    rw [betaMap_eq_mul_sub_pow_mid hn hJo, hx₀, mul_pow, two_inv_pow_natCard_pow (F := F) t,
      mem_skewSubspace_iff_pow_eq_neg.mp hw,
      show (2 : E)⁻¹ * w - (2 : E)⁻¹ * -w = (2 : E)⁻¹ * (2 * w) by ring,
      inv_mul_cancel_left₀ h2]

/-- **Lemma 2.1(7), sharp `iff` repair** (`\label{lem:techn}`, `main.tex`, line 249; see
`README.md#formalization-notes` Item 1):
$\mathrm{Im}(\beta_{m,\sigma}) = W \iff m \in \mathbb{F}_{q^t} \land m \ne 0$.
-/
theorem range_betaMap_eq_skewSubspace_iff (hchar : ringChar F ≠ 2) {t J : ℕ} (ht : 1 ≤ t)
    (hn : Module.finrank F E = 2 * t) (hJ : Nat.Coprime J (2 * t)) {m : E} :
    LinearMap.range (betaMap F E t J m) = skewSubspace F E t ↔
      m ∈ midField F E t ∧ m ≠ 0 := by
  rw [range_betaMap_eq_map_mulLeft hchar hn hJ m]
  obtain ⟨w₀, hw₀_mem, hw₀_ne, _⟩ := exists_skewSubspace_basis_elem hchar ht hn
  refine ⟨fun heq ↦ ?_, fun ⟨hm, hm0⟩ ↦ ?_⟩
  · have hmw₀ : m * w₀ ∈ skewSubspace F E t := heq ▸ Submodule.mem_map_of_mem hw₀_mem
    have hm0 : m ≠ 0 := fun h0 ↦ by
      subst h0
      have hw₀_in : w₀ ∈ (skewSubspace F E t).map (LinearMap.mulLeft F (0 : E)) := by rwa [heq]
      obtain ⟨_, _, hu⟩ := Submodule.mem_map.mp hw₀_in
      simp at hu; exact hw₀_ne hu.symm
    refine ⟨?_, hm0⟩
    have hprod := mul_mem_midField_of_mem_skewSubspace hmw₀ (inv_mem_skewSubspace hw₀_mem)
    rwa [mul_inv_cancel_right₀ hw₀_ne] at hprod
  · ext y; simp only [Submodule.mem_map, LinearMap.mulLeft_apply]
    exact ⟨fun ⟨w, hw, hmw⟩ ↦ hmw ▸ mul_mem_skewSubspace_of_mem_midField hm hw, fun hy ↦
      ⟨m⁻¹ * y, mul_mem_skewSubspace_of_mem_midField ((midField F E t).inv_mem hm) hy,
        mul_inv_cancel_left₀ hm0 y⟩⟩

/-- **Lemma 2.1(7)** (`\label{lem:techn}`, `main.tex`, line 249) under $m \in \mathbb{F}_{q^t}^*$.
-/
theorem range_betaMap (hchar : ringChar F ≠ 2) {t J : ℕ} (ht : 1 ≤ t)
    (hn : Module.finrank F E = 2 * t) (hJ : Nat.Coprime J (2 * t)) {m : E}
    (hm : m ∈ midField F E t) (hm0 : m ≠ 0) :
    LinearMap.range (betaMap F E t J m) = skewSubspace F E t :=
  (range_betaMap_eq_skewSubspace_iff hchar ht hn hJ).mpr ⟨hm, hm0⟩

/-- **Counterexample to literal Lemma 2.1(7)** (`README.md#formalization-notes` Item 1, `main.tex`,
lines 231, 249):
over $F = \mathbb{F}_3$ and $E = \mathbb{F}_{3^6}$ ($t = 3 \ge 3$, $n = 6$, $J = 1$), there exists
$m \in E \setminus \{0\}$ with $\mathrm{Im}(\beta_{m, q}) = \mathbb{F}_{3^3} \ne W$. -/
theorem counterexample_lem_techn_range_betaMap :
    ∃ m : GaloisField 3 6, m ≠ 0 ∧
      LinearMap.range (betaMap (ZMod 3) (GaloisField 3 6) 3 1 m) =
        (midField (ZMod 3) (GaloisField 3 6) 3).toSubmodule ∧
      LinearMap.range (betaMap (ZMod 3) (GaloisField 3 6) 3 1 m) ≠
        skewSubspace (ZMod 3) (GaloisField 3 6) 3 := by
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hn : Module.finrank (ZMod 3) (GaloisField 3 6) = 2 * 3 := GaloisField.finrank 3 (by decide)
  have ht : (1 : ℕ) ≤ 3 := by decide
  have hJ : Nat.Coprime 1 (2 * 3) := Nat.coprime_one_left _
  obtain ⟨m, hmW, hm0, _⟩ := exists_skewSubspace_basis_elem hchar ht hn
  refine ⟨m, hm0, ?_, ?_⟩
  · rw [range_betaMap_eq_map_mulLeft hchar hn hJ m]; ext y
    change (∃ w ∈ skewSubspace (ZMod 3) (GaloisField 3 6) 3, m * w = y) ↔
      y ∈ midField (ZMod 3) (GaloisField 3 6) 3
    refine ⟨fun ⟨w, hw, hmw⟩ ↦ hmw ▸ mul_mem_midField_of_mem_skewSubspace hmW hw, fun hy ↦ ?_⟩
    refine ⟨m⁻¹ * y, ?_, mul_inv_cancel_left₀ hm0 y⟩
    rw [mul_comm]; exact mul_mem_skewSubspace_of_mem_midField hy (inv_mem_skewSubspace hmW)
  · rw [ne_eq, range_betaMap_eq_skewSubspace_iff hchar ht hn hJ]
    rintro ⟨hmMid, _⟩
    have hc := isCompl_midField_skewSubspace hchar hn
    have hbot : m ∈ (midField (ZMod 3) (GaloisField 3 6) 3).toSubmodule ⊓
        skewSubspace (ZMod 3) (GaloisField 3 6) 3 := ⟨hmMid, hmW⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot] at hbot; exact hm0 hbot

end LemmaTechn

end Papers.arxiv_2402_14742
