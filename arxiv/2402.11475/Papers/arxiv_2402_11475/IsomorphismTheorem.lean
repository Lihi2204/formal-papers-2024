module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali,
   "On the isomorphism problem for power semigroups", arXiv:2402.11475 (2024-02-18),
   https://arxiv.org/abs/2402.11475.
   Original paper copyright (c) 2024 Salvatore Tringali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2402_11475.PowerMorphisms
public import Papers.arxiv_2402_11475.CancellativeElements
public import Mathlib.Data.List.TFAE

/-!
# Isomorphism Theorem for Downward Complete Power Semigroups

This module proves the main isomorphism theorem for downward complete subsemigroups of power
semigroups of cancellative semigroups when at least one is commutative, deduces the global
isomorphism equivalence between $H \simeq^* K$, $\mathcal{P}(H) \simeq^* \mathcal{P}(K)$, and
$\mathcal{P}_{\mathrm{fin}}(H) \simeq^* \mathcal{P}_{\mathrm{fin}}(K)$ (together with additive
counterparts), and provides a concrete multiplicative non-vacuity and separation witness on
`Multiplicative ℕ` and `Multiplicative ℤ`.

## Main declarations

- `IsDownwardComplete.singletonSubsemigroup_le`,
  `IsAddDownwardComplete.singletonAddSubsemigroup_le`: any downward complete subsemigroup contains
  all singletons.
- `existsUnique_singleton_image_of_isDownwardComplete`,
  `restrictEquivOfDownwardComplete`, `restrictEquivOfDownwardComplete_def`,
  `restrictEquivOfDownwardComplete_singleton`, `restrictEquivOfDownwardComplete_symm_singleton`,
  `singletonMulEquiv_restrictEquivOfDownwardComplete`,
  `exists_mulEquiv_restrict_of_isDownwardComplete` (and additive counterparts): every isomorphism
  $P \simeq^* Q$ between downward complete subsemigroups over cancellative semigroups (at least
  one commutative) maps singletons to singletons and restricts to an isomorphism $H \simeq^* K$.
- `globalIso_tfae`, `nonempty_powerSemigroup_mulEquiv_iff`,
  `nonempty_finPowerSemigroup_mulEquiv_iff`,
  `nonempty_powerSemigroup_mulEquiv_iff_finPowerSemigroup` (and additive counterparts): global
  isomorphism equivalence between $\mathcal{P}(H) \simeq^* \mathcal{P}(K)$,
  $\mathcal{P}_{\mathrm{fin}}(H) \simeq^* \mathcal{P}_{\mathrm{fin}}(K)$, and $H \simeq^* K$.
- `multiplicative_powerSemigroup_witness`: concrete multiplicative non-vacuity witness on
  `Multiplicative ℕ` and `Multiplicative ℤ`, verifying `restrictEquivOfDownwardComplete` recovery
  and separating $\mathcal{P}(\mathrm{Multiplicative}\;\mathbb{N})$ from
  $\mathcal{P}(\mathrm{Multiplicative}\;\mathbb{Z})$.

## Source correspondence

- Specification file: `tringali.tex` (`arXiv:2402.11475`):
  - Section 1 & Section 2, Theorem 2.4 (`\label{thm:2.4}`, lines 134–136, 246–252):
    `existsUnique_singleton_image_of_isDownwardComplete`, `restrictEquivOfDownwardComplete`,
    `restrictEquivOfDownwardComplete_singleton`,
    `restrictEquivOfDownwardComplete_symm_singleton`,
    `singletonMulEquiv_restrictEquivOfDownwardComplete`,
    `exists_mulEquiv_restrict_of_isDownwardComplete`.
  - Section 1 & Section 2, Corollary 2.4 (`\label{cor:2.4}`, lines 136–137, 254–265):
    `globalIso_tfae`, `nonempty_powerSemigroup_mulEquiv_iff`,
    `nonempty_finPowerSemigroup_mulEquiv_iff`,
    `nonempty_powerSemigroup_mulEquiv_iff_finPowerSemigroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_11475

section MainTheorem

universe u v

namespace IsDownwardComplete

/-- Any downward complete subsemigroup of $\mathcal{P}(S)$ contains `singletonSubsemigroup S`. -/
@[to_additive singletonAddSubsemigroup_le
/-- Any downward complete additive subsemigroup of $\mathcal{P}(S)$ contains
`singletonAddSubsemigroup S`. -/]
lemma singletonSubsemigroup_le {S : Type*} [Mul S]
    {P : Subsemigroup (PowerSemigroup S)} (hP : IsDownwardComplete P) :
    singletonSubsemigroup S ≤ P :=
  fun _ hx ↦ let ⟨x, h⟩ := mem_singletonSubsemigroup.mp hx; h ▸ hP.singleton_mem x

end IsDownwardComplete

@[to_additive]
private lemma isMulCommutative_both {H : Type u} {K : Type v} [Mul H] [Mul K]
    (hcomm : IsMulCommutative H ∨ IsMulCommutative K)
    {P : Subsemigroup (PowerSemigroup H)} {Q : Subsemigroup (PowerSemigroup K)}
    (hP : IsDownwardComplete P) (hQ : IsDownwardComplete Q) (f : P ≃* Q) :
    IsMulCommutative H ∧ IsMulCommutative K :=
  hcomm.elim
    (fun h ↦ ⟨h, @isMulCommutative_of_mulEquiv_left H K _ _ h P Q hQ f⟩)
    (fun h ↦ ⟨@isMulCommutative_of_mulEquiv_right H K _ _ h P Q hP f, h⟩)

/-- Given cancellative semigroups $H, K$ with at least one commutative and an isomorphism
$f : P \simeq^* Q$ between downward complete subsemigroups of $\mathcal{P}(H)$ and
$\mathcal{P}(K)$, each singleton $\{x\} \in P$ maps under $f$ to a unique singleton
$\{y\} \in Q$. -/
@[to_additive existsUnique_singleton_image_of_isAddDownwardComplete
/-- Given additively cancellative additive semigroups $H, K$ with at least one commutative and
an additive isomorphism $f : P \simeq^+ Q$ between downward complete additive subsemigroups of
$\mathcal{P}(H)$ and $\mathcal{P}(K)$, each singleton $\{x\} \in P$ maps under $f$ to a unique
singleton $\{y\} \in Q$. -/]
theorem existsUnique_singleton_image_of_isDownwardComplete {H : Type u} {K : Type v}
    [Semigroup H] [IsCancelMul H] [Semigroup K] [IsCancelMul K]
    (hcomm : IsMulCommutative H ∨ IsMulCommutative K)
    {P : Subsemigroup (PowerSemigroup H)} {Q : Subsemigroup (PowerSemigroup K)}
    (hP : IsDownwardComplete P) (hQ : IsDownwardComplete Q) (f : P ≃* Q) (x : H) :
    ∃! y : K,
      (f ⟨PowerSemigroup.singleton x, hP.singleton_mem x⟩ : PowerSemigroup K) =
        PowerSemigroup.singleton y := by
  have hc := isMulCommutative_both hcomm hP hQ f
  let commK : CommSemigroup K := { ‹Semigroup K› with mul_comm := @mul_comm' K _ hc.2 }
  have hreg_x : IsRegular (⟨PowerSemigroup.singleton x, hP.singleton_mem x⟩ : P) :=
    (isRegular_singleton_mem_iff hP x).mpr (IsRegular.all x)
  have hreg_fx : IsRegular (f ⟨PowerSemigroup.singleton x, hP.singleton_mem x⟩) :=
    isRegular_map_mulEquiv hreg_x f
  obtain ⟨y, hy⟩ :=
    (@isRegular_iff_exists_singleton_of_isCancelMul K commK ‹IsCancelMul K› Q hQ _).mp hreg_fx
  exact ⟨y, hy, fun z hz ↦ PowerSemigroup.singleton_inj.mp (hz.symm.trans hy)⟩

/-- Restriction of an isomorphism $f : P \simeq^* Q$ between downward complete subsemigroups of
power semigroups (over cancellative semigroups $H, K$ with at least one commutative) to a
multiplicative isomorphism $H \simeq^* K$. -/
@[to_additive restrictAddEquivOfDownwardComplete
/-- Restriction of an additive isomorphism $f : P \simeq^+ Q$ between downward complete additive
subsemigroups of additive power semigroups (over additively cancellative additive semigroups
$H, K$ with at least one commutative) to an additive isomorphism $H \simeq^+ K$. -/]
noncomputable def restrictEquivOfDownwardComplete {H : Type u} {K : Type v}
    [Semigroup H] [IsCancelMul H] [Semigroup K] [IsCancelMul K]
    (hcomm : IsMulCommutative H ∨ IsMulCommutative K)
    {P : Subsemigroup (PowerSemigroup H)} {Q : Subsemigroup (PowerSemigroup K)}
    (hP : IsDownwardComplete P) (hQ : IsDownwardComplete Q) (f : P ≃* Q) :
    H ≃* K where
  toFun x := (existsUnique_singleton_image_of_isDownwardComplete hcomm hP hQ f x).choose
  invFun y :=
    (existsUnique_singleton_image_of_isDownwardComplete hcomm.symm hQ hP f.symm y).choose
  left_inv x := by
    have hfx :
        (f ⟨PowerSemigroup.singleton x, hP.singleton_mem x⟩ : PowerSemigroup K) =
          PowerSemigroup.singleton
            (existsUnique_singleton_image_of_isDownwardComplete hcomm hP hQ f x).choose :=
      (existsUnique_singleton_image_of_isDownwardComplete hcomm hP hQ f x).choose_spec.1
    have hfy :
        (f.symm ⟨PowerSemigroup.singleton
            (existsUnique_singleton_image_of_isDownwardComplete hcomm hP hQ f x).choose,
            hQ.singleton_mem _⟩ : PowerSemigroup H) =
          PowerSemigroup.singleton
            (existsUnique_singleton_image_of_isDownwardComplete hcomm.symm hQ hP f.symm
              (existsUnique_singleton_image_of_isDownwardComplete
                hcomm hP hQ f x).choose).choose :=
      (existsUnique_singleton_image_of_isDownwardComplete hcomm.symm hQ hP f.symm _).choose_spec.1
    have hsub :
        (⟨PowerSemigroup.singleton
            (existsUnique_singleton_image_of_isDownwardComplete hcomm hP hQ f x).choose,
            hQ.singleton_mem _⟩ : Q) =
          f ⟨PowerSemigroup.singleton x, hP.singleton_mem x⟩ :=
      Subtype.ext hfx.symm
    have hinv :
        f.symm ⟨PowerSemigroup.singleton
            (existsUnique_singleton_image_of_isDownwardComplete hcomm hP hQ f x).choose,
            hQ.singleton_mem _⟩ =
          ⟨PowerSemigroup.singleton x, hP.singleton_mem x⟩ := by
      rw [hsub, f.symm_apply_apply]
    exact PowerSemigroup.singleton_inj.mp (hfy.symm.trans (congrArg Subtype.val hinv))
  right_inv y := by
    have hfy :
        (f.symm ⟨PowerSemigroup.singleton y, hQ.singleton_mem y⟩ : PowerSemigroup H) =
          PowerSemigroup.singleton
            (existsUnique_singleton_image_of_isDownwardComplete
              hcomm.symm hQ hP f.symm y).choose :=
      (existsUnique_singleton_image_of_isDownwardComplete hcomm.symm hQ hP f.symm y).choose_spec.1
    have hfx :
        (f ⟨PowerSemigroup.singleton
            (existsUnique_singleton_image_of_isDownwardComplete
              hcomm.symm hQ hP f.symm y).choose,
            hP.singleton_mem _⟩ : PowerSemigroup K) =
          PowerSemigroup.singleton
            (existsUnique_singleton_image_of_isDownwardComplete hcomm hP hQ f
              (existsUnique_singleton_image_of_isDownwardComplete
                hcomm.symm hQ hP f.symm y).choose).choose :=
      (existsUnique_singleton_image_of_isDownwardComplete hcomm hP hQ f _).choose_spec.1
    have hsub :
        (⟨PowerSemigroup.singleton
            (existsUnique_singleton_image_of_isDownwardComplete
              hcomm.symm hQ hP f.symm y).choose,
            hP.singleton_mem _⟩ : P) =
          f.symm ⟨PowerSemigroup.singleton y, hQ.singleton_mem y⟩ :=
      Subtype.ext hfy.symm
    have hinv :
        f ⟨PowerSemigroup.singleton
            (existsUnique_singleton_image_of_isDownwardComplete
              hcomm.symm hQ hP f.symm y).choose,
            hP.singleton_mem _⟩ =
          ⟨PowerSemigroup.singleton y, hQ.singleton_mem y⟩ := by
      rw [hsub, f.apply_symm_apply]
    exact PowerSemigroup.singleton_inj.mp (hfx.symm.trans (congrArg Subtype.val hinv))
  map_mul' x₁ x₂ := by
    have h12 :
        (f ⟨PowerSemigroup.singleton (x₁ * x₂), hP.singleton_mem (x₁ * x₂)⟩ :
            PowerSemigroup K) =
          PowerSemigroup.singleton
            (existsUnique_singleton_image_of_isDownwardComplete
              hcomm hP hQ f (x₁ * x₂)).choose :=
      (existsUnique_singleton_image_of_isDownwardComplete hcomm hP hQ f (x₁ * x₂)).choose_spec.1
    have h1 :
        (f ⟨PowerSemigroup.singleton x₁, hP.singleton_mem x₁⟩ : PowerSemigroup K) =
          PowerSemigroup.singleton
            (existsUnique_singleton_image_of_isDownwardComplete hcomm hP hQ f x₁).choose :=
      (existsUnique_singleton_image_of_isDownwardComplete hcomm hP hQ f x₁).choose_spec.1
    have h2 :
        (f ⟨PowerSemigroup.singleton x₂, hP.singleton_mem x₂⟩ : PowerSemigroup K) =
          PowerSemigroup.singleton
            (existsUnique_singleton_image_of_isDownwardComplete hcomm hP hQ f x₂).choose :=
      (existsUnique_singleton_image_of_isDownwardComplete hcomm hP hQ f x₂).choose_spec.1
    have hsing_mul :
        (⟨PowerSemigroup.singleton (x₁ * x₂), hP.singleton_mem (x₁ * x₂)⟩ : P) =
          ⟨PowerSemigroup.singleton x₁, hP.singleton_mem x₁⟩ *
            ⟨PowerSemigroup.singleton x₂, hP.singleton_mem x₂⟩ :=
      Subtype.ext (PowerSemigroup.singleton_mul_singleton x₁ x₂).symm
    have hmul :
        (f ⟨PowerSemigroup.singleton (x₁ * x₂), hP.singleton_mem (x₁ * x₂)⟩ :
            PowerSemigroup K) =
          (f ⟨PowerSemigroup.singleton x₁, hP.singleton_mem x₁⟩ : PowerSemigroup K) *
            (f ⟨PowerSemigroup.singleton x₂, hP.singleton_mem x₂⟩ : PowerSemigroup K) := by
      rw [hsing_mul, map_mul]
      rfl
    rw [h12, h1, h2, PowerSemigroup.singleton_mul_singleton, PowerSemigroup.singleton_inj] at hmul
    exact hmul

/-- Definitional unfolding of `restrictEquivOfDownwardComplete`. -/
@[to_additive restrictAddEquivOfDownwardComplete_def
/-- Definitional unfolding of `restrictAddEquivOfDownwardComplete`. -/]
lemma restrictEquivOfDownwardComplete_def {H : Type u} {K : Type v}
    [Semigroup H] [IsCancelMul H] [Semigroup K] [IsCancelMul K]
    (hcomm : IsMulCommutative H ∨ IsMulCommutative K)
    {P : Subsemigroup (PowerSemigroup H)} {Q : Subsemigroup (PowerSemigroup K)}
    (hP : IsDownwardComplete P) (hQ : IsDownwardComplete Q) (f : P ≃* Q) (x : H) :
    restrictEquivOfDownwardComplete hcomm hP hQ f x =
      (existsUnique_singleton_image_of_isDownwardComplete hcomm hP hQ f x).choose := by
  rfl

/-- Evaluating $f$ on the singleton $\{x\} \in P$ yields the singleton of
`restrictEquivOfDownwardComplete hcomm hP hQ f x`. -/
@[to_additive restrictAddEquivOfDownwardComplete_singleton
/-- Evaluating $f$ on the singleton $\{x\} \in P$ yields the singleton of
`restrictAddEquivOfDownwardComplete hcomm hP hQ f x`. -/]
theorem restrictEquivOfDownwardComplete_singleton {H : Type u} {K : Type v}
    [Semigroup H] [IsCancelMul H] [Semigroup K] [IsCancelMul K]
    (hcomm : IsMulCommutative H ∨ IsMulCommutative K)
    {P : Subsemigroup (PowerSemigroup H)} {Q : Subsemigroup (PowerSemigroup K)}
    (hP : IsDownwardComplete P) (hQ : IsDownwardComplete Q) (f : P ≃* Q) (x : H) :
    (f ⟨PowerSemigroup.singleton x, hP.singleton_mem x⟩ : PowerSemigroup K) =
      PowerSemigroup.singleton (restrictEquivOfDownwardComplete hcomm hP hQ f x) :=
  (existsUnique_singleton_image_of_isDownwardComplete hcomm hP hQ f x).choose_spec.1

/-- Evaluating $f^{-1}$ on the singleton $\{y\} \in Q$ yields the singleton of
`(restrictEquivOfDownwardComplete hcomm hP hQ f).symm y`. -/
@[to_additive restrictAddEquivOfDownwardComplete_symm_singleton
/-- Evaluating $f^{-1}$ on the singleton $\{y\} \in Q$ yields the singleton of
`(restrictAddEquivOfDownwardComplete hcomm hP hQ f).symm y`. -/]
theorem restrictEquivOfDownwardComplete_symm_singleton {H : Type u} {K : Type v}
    [Semigroup H] [IsCancelMul H] [Semigroup K] [IsCancelMul K]
    (hcomm : IsMulCommutative H ∨ IsMulCommutative K)
    {P : Subsemigroup (PowerSemigroup H)} {Q : Subsemigroup (PowerSemigroup K)}
    (hP : IsDownwardComplete P) (hQ : IsDownwardComplete Q) (f : P ≃* Q) (y : K) :
    (f.symm ⟨PowerSemigroup.singleton y, hQ.singleton_mem y⟩ : PowerSemigroup H) =
      PowerSemigroup.singleton ((restrictEquivOfDownwardComplete hcomm hP hQ f).symm y) :=
  (existsUnique_singleton_image_of_isDownwardComplete hcomm.symm hQ hP f.symm y).choose_spec.1

/-- On the subsemigroup of singletons `singletonSubsemigroup H`, $f$ restricts to
`singletonMulEquiv K ∘ restrictEquivOfDownwardComplete hcomm hP hQ f ∘
(singletonMulEquiv H).symm`. -/
@[to_additive singletonAddEquiv_restrictAddEquivOfDownwardComplete
/-- On the additive subsemigroup of singletons `singletonAddSubsemigroup H`, $f$ restricts to
`singletonAddEquiv K ∘ restrictAddEquivOfDownwardComplete hcomm hP hQ f ∘
(singletonAddEquiv H).symm`. -/]
theorem singletonMulEquiv_restrictEquivOfDownwardComplete {H : Type u} {K : Type v}
    [Semigroup H] [IsCancelMul H] [Semigroup K] [IsCancelMul K]
    (hcomm : IsMulCommutative H ∨ IsMulCommutative K)
    {P : Subsemigroup (PowerSemigroup H)} {Q : Subsemigroup (PowerSemigroup K)}
    (hP : IsDownwardComplete P) (hQ : IsDownwardComplete Q) (f : P ≃* Q)
    (X : singletonSubsemigroup H) :
    (f ⟨(X : PowerSemigroup H), hP.singletonSubsemigroup_le X.2⟩ : PowerSemigroup K) =
      ((singletonMulEquiv K ∘ restrictEquivOfDownwardComplete hcomm hP hQ f ∘
        (singletonMulEquiv H).symm) X : PowerSemigroup K) := by
  let x : H := (singletonMulEquiv H).symm X
  have hx : (X : PowerSemigroup H) = PowerSemigroup.singleton x := by
    have heq : X = singletonMulEquiv H x := ((singletonMulEquiv H).apply_symm_apply X).symm
    exact (congrArg Subtype.val heq).trans (coe_singletonMulEquiv_apply x)
  have hmem :
      (⟨(X : PowerSemigroup H), hP.singletonSubsemigroup_le X.2⟩ : P) =
        ⟨PowerSemigroup.singleton x, hP.singleton_mem x⟩ :=
    Subtype.ext hx
  rw [hmem, restrictEquivOfDownwardComplete_singleton hcomm hP hQ f x]
  exact (coe_singletonMulEquiv_apply _).symm

/-- Every isomorphism $f : P \simeq^* Q$ between downward complete subsemigroups of
$\mathcal{P}(H)$ and $\mathcal{P}(K)$ (for cancellative semigroups $H, K$, at least one
commutative) induces an isomorphism $g : H \simeq^* K$ compatible with singletons in both
directions. -/
@[to_additive exists_addEquiv_restrict_of_isAddDownwardComplete
/-- Every additive isomorphism $f : P \simeq^+ Q$ between downward complete additive
subsemigroups of $\mathcal{P}(H)$ and $\mathcal{P}(K)$ (for additively cancellative additive
semigroups $H, K$, at least one commutative) induces an additive isomorphism $g : H \simeq^+ K$
compatible with singletons in both directions. -/]
theorem exists_mulEquiv_restrict_of_isDownwardComplete {H : Type u} {K : Type v}
    [Semigroup H] [IsCancelMul H] [Semigroup K] [IsCancelMul K]
    (hcomm : IsMulCommutative H ∨ IsMulCommutative K)
    {P : Subsemigroup (PowerSemigroup H)} {Q : Subsemigroup (PowerSemigroup K)}
    (hP : IsDownwardComplete P) (hQ : IsDownwardComplete Q) (f : P ≃* Q) :
    ∃ g : H ≃* K,
      (∀ x : H,
        (f ⟨PowerSemigroup.singleton x, hP.singleton_mem x⟩ : PowerSemigroup K) =
          PowerSemigroup.singleton (g x)) ∧
      (∀ y : K,
        (f.symm ⟨PowerSemigroup.singleton y, hQ.singleton_mem y⟩ : PowerSemigroup H) =
          PowerSemigroup.singleton (g.symm y)) :=
  ⟨restrictEquivOfDownwardComplete hcomm hP hQ f,
    restrictEquivOfDownwardComplete_singleton hcomm hP hQ f,
    restrictEquivOfDownwardComplete_symm_singleton hcomm hP hQ f⟩

/-- For cancellative semigroups $H$ and $K$ with at least one commutative, the existence of
isomorphisms $\mathcal{P}(H) \simeq^* \mathcal{P}(K)$,
$\mathcal{P}_{\mathrm{fin}}(H) \simeq^* \mathcal{P}_{\mathrm{fin}}(K)$, and $H \simeq^* K$
are all equivalent. -/
@[to_additive addGlobalIso_tfae
/-- For additively cancellative additive semigroups $H$ and $K$ with at least one commutative,
the existence of additive isomorphisms $\mathcal{P}(H) \simeq^+ \mathcal{P}(K)$,
$\mathcal{P}_{\mathrm{fin}}(H) \simeq^+ \mathcal{P}_{\mathrm{fin}}(K)$, and $H \simeq^+ K$
are all equivalent. -/]
theorem globalIso_tfae {H : Type u} {K : Type v}
    [Semigroup H] [IsCancelMul H] [Semigroup K] [IsCancelMul K]
    (hcomm : IsMulCommutative H ∨ IsMulCommutative K) :
    [Nonempty (PowerSemigroup H ≃* PowerSemigroup K),
      Nonempty (FinPowerSemigroup H ≃* FinPowerSemigroup K),
      Nonempty (H ≃* K)].TFAE := by
  have h13 : Nonempty (PowerSemigroup H ≃* PowerSemigroup K) → Nonempty (H ≃* K) := by
    rintro ⟨f⟩
    let fTop :
        (⊤ : Subsemigroup (PowerSemigroup H)) ≃* (⊤ : Subsemigroup (PowerSemigroup K)) :=
      (Subsemigroup.topEquiv.trans f).trans Subsemigroup.topEquiv.symm
    exact ⟨restrictEquivOfDownwardComplete hcomm
      isDownwardComplete_top isDownwardComplete_top fTop⟩
  have h23 : Nonempty (FinPowerSemigroup H ≃* FinPowerSemigroup K) → Nonempty (H ≃* K) := by
    rintro ⟨f⟩
    let fFin : finSubsemigroup H ≃* finSubsemigroup K :=
      ((finMulEquivFinSubsemigroup H).symm.trans f).trans (finMulEquivFinSubsemigroup K)
    exact ⟨restrictEquivOfDownwardComplete hcomm
      isDownwardComplete_finSubsemigroup isDownwardComplete_finSubsemigroup fFin⟩
  have h31 : Nonempty (H ≃* K) → Nonempty (PowerSemigroup H ≃* PowerSemigroup K) :=
    fun ⟨g⟩ ↦ ⟨powerSemigroupCongr g⟩
  have h32 : Nonempty (H ≃* K) → Nonempty (FinPowerSemigroup H ≃* FinPowerSemigroup K) :=
    fun ⟨g⟩ ↦ ⟨finPowerSemigroupCongr g⟩
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl)
  · exact Iff.rfl
  · exact ⟨fun h ↦ h32 (h13 h), fun h ↦ h31 (h23 h)⟩
  · exact ⟨h13, h31⟩
  · exact ⟨fun h ↦ h31 (h23 h), fun h ↦ h32 (h13 h)⟩
  · exact Iff.rfl
  · exact ⟨h23, h32⟩
  · exact ⟨h31, h13⟩
  · exact ⟨h32, h23⟩
  · exact Iff.rfl

/-- Two cancellative semigroups $H, K$, at least one commutative, are globally isomorphic
($\mathcal{P}(H) \simeq^* \mathcal{P}(K)$) if and only if $H \simeq^* K$. -/
@[to_additive nonempty_addPowerSemigroup_addEquiv_iff
/-- Two additively cancellative additive semigroups $H, K$, at least one commutative, are
globally additively isomorphic ($\mathcal{P}(H) \simeq^+ \mathcal{P}(K)$) if and only if
$H \simeq^+ K$. -/]
theorem nonempty_powerSemigroup_mulEquiv_iff {H : Type u} {K : Type v}
    [Semigroup H] [IsCancelMul H] [Semigroup K] [IsCancelMul K]
    (hcomm : IsMulCommutative H ∨ IsMulCommutative K) :
    Nonempty (PowerSemigroup H ≃* PowerSemigroup K) ↔ Nonempty (H ≃* K) :=
  (globalIso_tfae hcomm).out 1 3

/-- For cancellative semigroups $H, K$, at least one commutative,
$\mathcal{P}_{\mathrm{fin}}(H) \simeq^* \mathcal{P}_{\mathrm{fin}}(K)$ if and only if
$H \simeq^* K$. -/
@[to_additive nonempty_finAddPowerSemigroup_addEquiv_iff
/-- For additively cancellative additive semigroups $H, K$, at least one commutative,
$\mathcal{P}_{\mathrm{fin}}(H) \simeq^+ \mathcal{P}_{\mathrm{fin}}(K)$ if and only if
$H \simeq^+ K$. -/]
theorem nonempty_finPowerSemigroup_mulEquiv_iff {H : Type u} {K : Type v}
    [Semigroup H] [IsCancelMul H] [Semigroup K] [IsCancelMul K]
    (hcomm : IsMulCommutative H ∨ IsMulCommutative K) :
    Nonempty (FinPowerSemigroup H ≃* FinPowerSemigroup K) ↔ Nonempty (H ≃* K) :=
  (globalIso_tfae hcomm).out 2 3

/-- For cancellative semigroups $H, K$, at least one commutative,
$\mathcal{P}(H) \simeq^* \mathcal{P}(K)$ if and only if
$\mathcal{P}_{\mathrm{fin}}(H) \simeq^* \mathcal{P}_{\mathrm{fin}}(K)$. -/
@[to_additive nonempty_addPowerSemigroup_addEquiv_iff_finAddPowerSemigroup
/-- For additively cancellative additive semigroups $H, K$, at least one commutative,
$\mathcal{P}(H) \simeq^+ \mathcal{P}(K)$ if and only if
$\mathcal{P}_{\mathrm{fin}}(H) \simeq^+ \mathcal{P}_{\mathrm{fin}}(K)$. -/]
theorem nonempty_powerSemigroup_mulEquiv_iff_finPowerSemigroup {H : Type u} {K : Type v}
    [Semigroup H] [IsCancelMul H] [Semigroup K] [IsCancelMul K]
    (hcomm : IsMulCommutative H ∨ IsMulCommutative K) :
    Nonempty (PowerSemigroup H ≃* PowerSemigroup K) ↔
      Nonempty (FinPowerSemigroup H ≃* FinPowerSemigroup K) :=
  (globalIso_tfae hcomm).out 1 2

end MainTheorem

section MultiplicativeWitness

/-- Concrete multiplicative non-vacuity and separation witness on `Multiplicative ℕ` and
`Multiplicative ℤ`: both are cancellative commutative multiplicative semigroups, restricting the
identity isomorphism on `finSubsemigroup (Multiplicative ℕ)` via
`restrictEquivOfDownwardComplete` recovers `MulEquiv.refl (Multiplicative ℕ)`, both large and
finitary power semigroups of `Multiplicative ℕ` admit self-isomorphisms, and neither the large
nor the finitary power semigroups of `Multiplicative ℕ` and `Multiplicative ℤ` are isomorphic
(as `Multiplicative ℤ` has a non-identity unit whereas `Multiplicative ℕ` has only `1` as a
unit). -/
theorem multiplicative_powerSemigroup_witness :
    IsCancelMul (Multiplicative ℕ) ∧
      IsCancelMul (Multiplicative ℤ) ∧
      IsMulCommutative (Multiplicative ℕ) ∧
      IsMulCommutative (Multiplicative ℤ) ∧
      IsDownwardComplete (finSubsemigroup (Multiplicative ℕ)) ∧
      restrictEquivOfDownwardComplete (Or.inl inferInstance)
        (isDownwardComplete_finSubsemigroup (S := Multiplicative ℕ))
        (isDownwardComplete_finSubsemigroup (S := Multiplicative ℕ))
        (MulEquiv.refl (finSubsemigroup (Multiplicative ℕ))) =
        MulEquiv.refl (Multiplicative ℕ) ∧
      Nonempty (PowerSemigroup (Multiplicative ℕ) ≃* PowerSemigroup (Multiplicative ℕ)) ∧
      Nonempty (FinPowerSemigroup (Multiplicative ℕ) ≃* FinPowerSemigroup (Multiplicative ℕ)) ∧
      IsEmpty (PowerSemigroup (Multiplicative ℕ) ≃* PowerSemigroup (Multiplicative ℤ)) ∧
      IsEmpty (FinPowerSemigroup (Multiplicative ℕ) ≃* FinPowerSemigroup (Multiplicative ℤ)) := by
  have hrec :
      restrictEquivOfDownwardComplete (Or.inl inferInstance)
          (isDownwardComplete_finSubsemigroup (S := Multiplicative ℕ))
          (isDownwardComplete_finSubsemigroup (S := Multiplicative ℕ))
          (MulEquiv.refl (finSubsemigroup (Multiplicative ℕ))) =
        MulEquiv.refl (Multiplicative ℕ) := by
    apply MulEquiv.ext
    intro x
    have hsing := restrictEquivOfDownwardComplete_singleton (Or.inl inferInstance)
      (isDownwardComplete_finSubsemigroup (S := Multiplicative ℕ))
      (isDownwardComplete_finSubsemigroup (S := Multiplicative ℕ))
      (MulEquiv.refl (finSubsemigroup (Multiplicative ℕ))) x
    exact PowerSemigroup.singleton_inj.mp hsing.symm
  have hne : ¬ Nonempty (Multiplicative ℕ ≃* Multiplicative ℤ) := by
    rintro ⟨g⟩
    have hg1 : g 1 = 1 := by
      have hidem : g 1 * g 1 = g 1 * 1 := by
        calc
          g 1 * g 1 = g (1 * 1) := (map_mul g 1 1).symm
          _ = g 1 := by rw [mul_one]
          _ = g 1 * 1 := (mul_one (g 1)).symm
      exact mul_left_cancel hidem
    let u : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
    let v : Multiplicative ℤ := Multiplicative.ofAdd (-1 : ℤ)
    have huv : u * v = 1 := by
      apply Multiplicative.toAdd.injective
      simp [u, v]
    have hinv : g.symm u * g.symm v = 1 := by
      apply g.injective
      rw [map_mul, g.apply_symm_apply, g.apply_symm_apply, huv, hg1]
    have hadd : Multiplicative.toAdd (g.symm u) + Multiplicative.toAdd (g.symm v) = 0 := by
      simpa using congrArg Multiplicative.toAdd hinv
    have hu0 : g.symm u = 1 := by
      apply Multiplicative.toAdd.injective
      simpa using Nat.add_eq_zero_iff.mp hadd |>.1
    have hu1 : u = 1 := by
      calc
        u = g (g.symm u) := (g.apply_symm_apply u).symm
        _ = g 1 := congrArg g hu0
        _ = 1 := hg1
    have hu1_add : (1 : ℤ) = 0 := by
      simpa [u] using congrArg Multiplicative.toAdd hu1
    omega
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    isDownwardComplete_finSubsemigroup, hrec,
    ⟨MulEquiv.refl (PowerSemigroup (Multiplicative ℕ))⟩,
    ⟨MulEquiv.refl (FinPowerSemigroup (Multiplicative ℕ))⟩, ?_, ?_⟩
  · exact not_nonempty_iff.mp fun h ↦
      hne ((nonempty_powerSemigroup_mulEquiv_iff (Or.inl inferInstance)).mp h)
  · exact not_nonempty_iff.mp fun h ↦
      hne ((nonempty_finPowerSemigroup_mulEquiv_iff (Or.inl inferInstance)).mp h)

end MultiplicativeWitness

end Papers.arxiv_2402_11475
