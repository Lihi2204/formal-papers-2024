module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José Joaquín Bernal, "Generalized Reed-Muller codes: A new construction of information sets",
   arXiv:2401.16911 (v1), https://arxiv.org/abs/2401.16911. Original paper copyright (c) 2024
   José Joaquín Bernal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2401_16911.AbelianCode.CheckPositions
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Check Positions for Two-Dimensional Abelian Codes and CRT Root Inversion

Formalization of the end of Section III (`\label{2dimcyclic}`) of José Joaquín Bernal,
*"Generalized Reed-Muller codes: A new construction of information sets"* (`arXiv:2401.16911v1`):

* `combinedRoot`: the primitive $n$-th root of unity $\beta_1^{\delta_1^2} \beta_2^{\delta_2^2}$
  matching the bivariate CRT reindexing (`abelianCodeOfDefiningSet_eq_reindex_combinedRoot`).
* **Theorem 10** (`\label{infosetabelian}`, `main.tex` lines 221–234):
  `isCheckPositions_abelianCheckPositions` ($\Gamma(\mathcal{C})$ for $\mathcal{C} \le
  \mathbb{A}(r_1, r_2)$) and `isCheckPositions_preimage_abelianCheckPositions`
  ($T^{-1}(\Gamma(\mathcal{C}))$ for $\mathcal{C}^* \le \mathbb{A}(n)$).
* **Erratum 1** (`main.tex` line 186): The printed text defines
  $(\beta_1, \beta_2) = (\alpha_1^{\delta_1^{-1}}, \alpha_2^{\delta_2^{-1}})$ for
  $T(1) = (\delta_1, \delta_2)$, which yields `combinedRoot T β₁ β₂ = α₁^δ₁ * α₂^δ₂` instead of
  $\alpha$ whenever $\delta_i^2 \not\equiv 1 \pmod{r_i}$. We prove the sharp repair
  `repaired_crt_roots` using $(\beta_1, \beta_2) = (\alpha_1^{\delta_1^{-2}},
  \alpha_2^{\delta_2^{-2}})$ and exhibit a concrete counterexample
  `counterexample_printed_crt_roots` over $\mathbb{F}_2$ and $\mathrm{GaloisField}\ 2\ 4$
  ($n = 15 = 5 \cdot 3$, $T(1) = (2, 1)$, $D^* = C_{15}(1)$).

## Main declarations

* `Papers.«arxiv-2401.16911».combinedRoot`,
  `Papers.«arxiv-2401.16911».isPrimitiveRoot_combinedRoot`,
  `Papers.«arxiv-2401.16911».abelianCodeOfDefiningSet_eq_reindex_combinedRoot`.
* `Papers.«arxiv-2401.16911».isCheckPositions_abelianCheckPositions`,
  `Papers.«arxiv-2401.16911».isCheckPositions_preimage_abelianCheckPositions`.
* `Papers.«arxiv-2401.16911».repaired_crt_roots`,
  `Papers.«arxiv-2401.16911».exists_isPrimitiveRoot_galoisField_two_four`,
  `Papers.«arxiv-2401.16911».counterexample_printed_crt_roots`.

## Source correspondence

* `main.tex`: CRT embedding and roots $(\beta_1, \beta_2)$
  (lines 184–192), Theorem 10 (`\label{infosetabelian}`, lines 221–240).

## Formalization Notes

* `main.tex` line 186 writes $(\beta_1, \beta_2) = (\alpha_1^{\delta_1^{-1}},
  \alpha_2^{\delta_2^{-1}})$, omitting the square on $\delta_i^{-1}$ needed so that
  $P(\beta_1^{T_1(a)}, \beta_2^{T_2(a)}) = \sum_i c_i (\beta_1^{\delta_1^2}
  \beta_2^{\delta_2^2})^{a i}$ coincides with $c(\alpha^a)$ under the CRT map $T$.
  Recorded in `README.md#formalization-notes` and proved via `repaired_crt_roots` and
  `counterexample_printed_crt_roots`.
-/

public section

namespace Papers.arxiv_2401_16911

open Finset

/-! ### 1. Combined CRT root and abelian check-position characterization -/

section InformationSetsSection

variable {F E : Type*} {n r₁ r₂ : ℕ}

/-- The primitive $n$-th root of unity $\beta_1^{\delta_1^2} \beta_2^{\delta_2^2}$ combined from
primitive $r_1$-th and $r_2$-th roots of unity $\beta_1, \beta_2$ and $T(1) = (\delta_1,
\delta_2)$. -/
def combinedRoot [CommMonoid E] (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (β₁ β₂ : E) : E :=
  β₁ ^ ((T 1).1 ^ 2).val * β₂ ^ ((T 1).2 ^ 2).val

/-- Defining equation for `combinedRoot`. -/
theorem combinedRoot_def [CommMonoid E] (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (β₁ β₂ : E) :
    combinedRoot T β₁ β₂ = β₁ ^ ((T 1).1 ^ 2).val * β₂ ^ ((T 1).2 ^ 2).val := by
  rw [combinedRoot]

private lemma fst_apply_eq [NeZero n] (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (a : ZMod n) :
    (T a).1 = (a.val : ZMod r₁) * (T 1).1 :=
  congrArg Prod.fst (addEquiv_eq_val_mul_one T a)

private lemma snd_apply_eq [NeZero n] (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (a : ZMod n) :
    (T a).2 = (a.val : ZMod r₂) * (T 1).2 :=
  congrArg Prod.snd (addEquiv_eq_val_mul_one T a)

private lemma card_eq_mul_of_addEquiv [NeZero n] [NeZero r₁] [NeZero r₂]
    (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) : n = r₁ * r₂ := by
  simpa [ZMod.card, Fintype.card_prod] using Fintype.card_congr T.toEquiv

private lemma natCast_val_mul_fst [NeZero n] [NeZero r₁] [NeZero r₂]
    (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (a b : ZMod n) :
    (((a * b).val : ℕ) : ZMod r₁) = (a.val : ZMod r₁) * (b.val : ZMod r₁) := by
  simpa only [ZMod.cast_eq_val, ZMod.castHom_apply] using
    map_mul (ZMod.castHom ⟨r₂, card_eq_mul_of_addEquiv T⟩ (ZMod r₁)) a b

private lemma natCast_val_mul_snd [NeZero n] [NeZero r₁] [NeZero r₂]
    (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (a b : ZMod n) :
    (((a * b).val : ℕ) : ZMod r₂) = (a.val : ZMod r₂) * (b.val : ZMod r₂) := by
  simpa only [ZMod.cast_eq_val, ZMod.castHom_apply] using
    map_mul (ZMod.castHom ⟨r₁, (card_eq_mul_of_addEquiv T).trans (mul_comm r₁ r₂)⟩ (ZMod r₂)) a b

private lemma combinedRoot_pow_val_eq [CommMonoid E] [NeZero n] [NeZero r₁] [NeZero r₂]
    (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) {β₁ β₂ : E} (hβ₁ : β₁ ^ r₁ = 1) (hβ₂ : β₂ ^ r₂ = 1)
    (z : ZMod n) :
    (combinedRoot T β₁ β₂) ^ z.val =
      β₁ ^ ((T z).1 * (T 1).1).val * β₂ ^ ((T z).2 * (T 1).2).val := by
  rw [combinedRoot_def, mul_pow, pow_val_pow_eq_pow_val_mul_natCast hβ₁ ((T 1).1 ^ 2) z.val,
    pow_val_pow_eq_pow_val_mul_natCast hβ₂ ((T 1).2 ^ 2) z.val]
  have h₁ : (T 1).1 ^ 2 * (z.val : ZMod r₁) = (T z).1 * (T 1).1 := by
    rw [fst_apply_eq T z]; ring
  have h₂ : (T 1).2 ^ 2 * (z.val : ZMod r₂) = (T z).2 * (T 1).2 := by
    rw [snd_apply_eq T z]; ring
  rw [h₁, h₂]

/-- When $\beta_1, \beta_2$ are primitive $r_1$-th and $r_2$-th roots of unity and
$T : \mathbb{Z}_n \simeq_+ \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$, `combinedRoot T β₁ β₂` is a
primitive $n$-th root of unity. -/
theorem isPrimitiveRoot_combinedRoot [CommMonoid E] [NeZero n] [NeZero r₁] [NeZero r₂]
    (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) {β₁ β₂ : E}
    (hβ₁ : IsPrimitiveRoot β₁ r₁) (hβ₂ : IsPrimitiveRoot β₂ r₂) :
    IsPrimitiveRoot (combinedRoot T β₁ β₂) n := by
  have hn := card_eq_mul_of_addEquiv T
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · have hpow₁ : ∀ c : ℕ, (β₁ ^ c) ^ n = 1 := fun c ↦ by
      rw [hn, ← pow_mul, mul_comm c (r₁ * r₂), mul_assoc, pow_mul, hβ₁.pow_eq_one, one_pow]
    have hpow₂ : ∀ c : ℕ, (β₂ ^ c) ^ n = 1 := fun c ↦ by
      rw [hn, mul_comm r₁ r₂, ← pow_mul, mul_comm c (r₂ * r₁), mul_assoc, pow_mul, hβ₂.pow_eq_one,
        one_pow]
    rw [combinedRoot_def, mul_pow, hpow₁, hpow₂, mul_one]
  · have hpow_z : ∀ z : ZMod n,
        β₁ ^ ((T z).1 * (T 1).1 * (k : ZMod r₁)).val *
          β₂ ^ ((T z).2 * (T 1).2 * (k : ZMod r₂)).val = 1 := fun z ↦ by
      have hz : (combinedRoot T β₁ β₂ ^ k) ^ z.val = 1 ^ z.val := congrArg (· ^ z.val) hk
      rw [one_pow, ← pow_mul, mul_comm k z.val, pow_mul,
        combinedRoot_pow_val_eq T hβ₁.pow_eq_one hβ₂.pow_eq_one, mul_pow,
        pow_val_pow_eq_pow_val_mul_natCast hβ₁.pow_eq_one,
        pow_val_pow_eq_pow_val_mul_natCast hβ₂.pow_eq_one] at hz
      exact hz
    have hk₁ : (k : ZMod r₁) = 0 := by
      have h1 := hpow_z (T.symm (1, 0))
      rw [T.apply_symm_apply] at h1
      dsimp only at h1
      rw [zero_mul, zero_mul, ZMod.val_zero, pow_zero, mul_one, one_mul] at h1
      have hval0 : ((T 1).1 * (k : ZMod r₁)).val = 0 :=
        Nat.eq_zero_of_dvd_of_lt (hβ₁.dvd_of_pow_eq_one _ h1) (ZMod.val_lt _)
      exact (isUnit_fst_one_addEquiv T).mul_right_eq_zero.mp
        (ZMod.val_injective r₁ (hval0.trans ZMod.val_zero.symm))
    have hk₂ : (k : ZMod r₂) = 0 := by
      have h2 := hpow_z (T.symm (0, 1))
      rw [T.apply_symm_apply] at h2
      dsimp only at h2
      rw [zero_mul, zero_mul, ZMod.val_zero, pow_zero, one_mul, one_mul] at h2
      have hval0 : ((T 1).2 * (k : ZMod r₂)).val = 0 :=
        Nat.eq_zero_of_dvd_of_lt (hβ₂.dvd_of_pow_eq_one _ h2) (ZMod.val_lt _)
      exact (isUnit_snd_one_addEquiv T).mul_right_eq_zero.mp
        (ZMod.val_injective r₂ (hval0.trans ZMod.val_zero.symm))
    have hTk : T (k : ZMod n) = 0 := by
      rw [addEquiv_eq_val_mul_one T (k : ZMod n)]
      have hmod₁ : (((k : ZMod n).val : ℕ) : ZMod r₁) = (k : ZMod r₁) := by
        simpa only [ZMod.cast_eq_val, ZMod.castHom_apply] using
          map_natCast (ZMod.castHom ⟨r₂, hn⟩ (ZMod r₁)) k
      have hmod₂ : (((k : ZMod n).val : ℕ) : ZMod r₂) = (k : ZMod r₂) := by
        simpa only [ZMod.cast_eq_val, ZMod.castHom_apply] using
          map_natCast (ZMod.castHom ⟨r₁, hn.trans (mul_comm r₁ r₂)⟩ (ZMod r₂)) k
      rw [hmod₁, hmod₂, hk₁, hk₂, zero_mul, zero_mul]
      rfl
    exact (ZMod.natCast_eq_zero_iff k n).mp (T.injective (hTk.trans (map_zero T).symm))

/-- Reindexing characterization: the abelian code with defining set $T(D^*)$ with respect to
$(\beta_1, \beta_2)$ coincides with the CRT-reindexed cyclic code with defining set $D^*$ with
respect to `combinedRoot T β₁ β₂`. -/
theorem abelianCodeOfDefiningSet_eq_reindex_combinedRoot [Field F] [Field E] [Algebra F E]
    [NeZero n] [NeZero r₁] [NeZero r₂] (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) {β₁ β₂ : E}
    (hβ₁ : IsPrimitiveRoot β₁ r₁) (hβ₂ : IsPrimitiveRoot β₂ r₂) (Dstar : Finset (ZMod n)) :
    abelianCodeOfDefiningSet F β₁ β₂ (Dstar.map T.toEquiv.toEmbedding) =
      TauCeti.reindex (cyclicCodeOfDefiningSet F (combinedRoot T β₁ β₂) Dstar) T.toEquiv.symm := by
  have hα := isPrimitiveRoot_combinedRoot T hβ₁ hβ₂
  have heval : ∀ a : ZMod n, ∀ P : ZMod r₁ × ZMod r₂ → F,
      evalAbelianWord (β₁ ^ (T a).1.val) (β₂ ^ (T a).2.val) P =
        evalCyclicWord ((combinedRoot T β₁ β₂) ^ a.val) (fun i ↦ P (T i)) := fun a P ↦ by
    rw [evalAbelianWord_def, evalCyclicWord_def]
    refine Fintype.sum_equiv T.toEquiv.symm
      (fun p : ZMod r₁ × ZMod r₂ ↦
        algebraMap F E (P p) * (β₁ ^ (T a).1.val) ^ p.1.val * (β₂ ^ (T a).2.val) ^ p.2.val)
      (fun i : ZMod n ↦ algebraMap F E (P (T i)) * ((combinedRoot T β₁ β₂) ^ a.val) ^ i.val)
      fun p ↦ ?_
    change _ = algebraMap F E (P (T (T.symm p))) * (combinedRoot T β₁ β₂ ^ a.val) ^ (T.symm p).val
    rw [T.apply_symm_apply, mul_assoc]
    congr 1
    rw [pow_val_pow_eq_pow_val_mul_natCast hα.pow_eq_one a (T.symm p).val, ZMod.natCast_zmod_val,
      combinedRoot_pow_val_eq T hβ₁.pow_eq_one hβ₂.pow_eq_one (a * T.symm p),
      pow_val_pow_eq_pow_val_mul_natCast hβ₁.pow_eq_one (T a).1 p.1.val,
      pow_val_pow_eq_pow_val_mul_natCast hβ₂.pow_eq_one (T a).2 p.2.val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    have h₁ : (T (a * T.symm p)).1 * (T 1).1 = (T a).1 * p.1 := by
      have hp₁ : ((T.symm p).val : ZMod r₁) * (T 1).1 = p.1 := by
        rw [← fst_apply_eq T (T.symm p), T.apply_symm_apply]
      rw [fst_apply_eq T (a * T.symm p), natCast_val_mul_fst T, fst_apply_eq T a]
      calc (a.val : ZMod r₁) * ((T.symm p).val : ZMod r₁) * (T 1).1 * (T 1).1
        = (a.val : ZMod r₁) * (T 1).1 * (((T.symm p).val : ZMod r₁) * (T 1).1) := by ring
      _ = (a.val : ZMod r₁) * (T 1).1 * p.1 := by rw [hp₁]
    have h₂ : (T (a * T.symm p)).2 * (T 1).2 = (T a).2 * p.2 := by
      have hp₂ : ((T.symm p).val : ZMod r₂) * (T 1).2 = p.2 := by
        rw [← snd_apply_eq T (T.symm p), T.apply_symm_apply]
      rw [snd_apply_eq T (a * T.symm p), natCast_val_mul_snd T, snd_apply_eq T a]
      calc (a.val : ZMod r₂) * ((T.symm p).val : ZMod r₂) * (T 1).2 * (T 1).2
        = (a.val : ZMod r₂) * (T 1).2 * (((T.symm p).val : ZMod r₂) * (T 1).2) := by ring
      _ = (a.val : ZMod r₂) * (T 1).2 * p.2 := by rw [hp₂]
    rw [h₁, h₂]
  ext P
  simp only [mem_abelianCodeOfDefiningSet_iff, TauCeti.mem_reindex, mem_cyclicCodeOfDefiningSet_iff,
    Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun h ↦ ⟨fun i ↦ P (T i), fun a ha ↦ ?_, fun p ↦ by simp⟩, ?_⟩
  · rw [← heval a P]
    exact h (T a) ⟨a, ha, rfl⟩
  · rintro ⟨c, hc, hcP⟩ _ ⟨a, ha, rfl⟩
    have hP : (fun i ↦ P (T i)) = c := by ext i; rw [← hcP (T i)]; simp
    change evalAbelianWord (β₁ ^ (T a).1.val) (β₂ ^ (T a).2.val) P = 0
    rw [heval a P, hP]
    exact hc a ha

/-- Over a finite field $F$ of size $q$ with $\gcd(q, n) = \gcd(q, r_1) = 1$, for any additive
isomorphism $T : \mathbb{Z}_n \simeq_+ \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$, primitive
$r_1$-th and $r_2$-th roots of unity $\beta_1, \beta_2 \in E$, $q$-cyclotomic-coset-closed set
$D^* \subseteq \mathbb{Z}_n$, suitable representatives $\overline{D^*}$, and $T_1$-equivalence
representatives $\mathcal{U} \subseteq \overline{D^*}$, the set $\Gamma(\mathcal{C})$ is a set
of check positions for $\mathcal{C} = \mathrm{abelianCodeOfDefiningSet}\ F\ \beta_1\ \beta_2\
T(D^*)$. -/
theorem isCheckPositions_abelianCheckPositions [Field F] [Fintype F] [Field E] [Algebra F E]
    [NeZero n] [NeZero r₁] [NeZero r₂] (hqn : Nat.Coprime (Fintype.card F) n)
    (hq₁ : Nat.Coprime (Fintype.card F) r₁) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) {β₁ β₂ : E}
    (hβ₁ : IsPrimitiveRoot β₁ r₁) (hβ₂ : IsPrimitiveRoot β₂ r₂) {Dstar Dbar U : Finset (ZMod n)}
    (hDstar : IsCyclotomicCosetClosed (Fintype.card F) n Dstar)
    (hSuit : IsSuitableRepresentatives (Fintype.card F) n r₁ r₂ T Dstar Dbar)
    (hU : IsEquivRepresentatives T Dbar U) :
    IsCheckPositions (abelianCodeOfDefiningSet F β₁ β₂ (Dstar.map T.toEquiv.toEmbedding))
      (abelianCheckPositions (Fintype.card F) n r₁ r₂ T Dbar U : Set (ZMod r₁ × ZMod r₂)) := by
  classical
  let q := Fintype.card F
  let C := abelianCodeOfDefiningSet F β₁ β₂ (Dstar.map T.toEquiv.toEmbedding)
  let Γ := abelianCheckPositions q n r₁ r₂ T Dbar U
  let I : Set (ZMod r₁ × ZMod r₂) := (Γ : Set (ZMod r₁ × ZMod r₂))ᶜ
  let res : C →ₗ[F] (I → F) :=
    (LinearMap.funLeft F F (Subtype.val : I → ZMod r₁ × ZMod r₂)).domRestrict C
  have hinj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro P hP
    ext x
    have hP0 : (P : ZMod r₁ × ZMod r₂ → F) = 0 :=
      eq_zero_of_mem_abelianCodeOfDefiningSet_of_notMem_abelianCheckPositions hqn hq₁ T hβ₁ hβ₂
        hDstar hSuit hU P.2 fun y hy ↦ congrFun hP ⟨y, hy⟩
    exact congrFun hP0 x
  have hdimC : Module.finrank F C = n - Dstar.card := by
    have hC : C = TauCeti.reindex (cyclicCodeOfDefiningSet F (combinedRoot T β₁ β₂) Dstar)
        T.toEquiv.symm :=
      abelianCodeOfDefiningSet_eq_reindex_combinedRoot T hβ₁ hβ₂ Dstar
    rw [hC, TauCeti.finrank_reindex, finrank_cyclicCodeOfDefiningSet hqn
      (isPrimitiveRoot_combinedRoot T hβ₁ hβ₂) Dstar hDstar]
  have htoFinset : I.toFinset = Γᶜ := by ext x; simp [I]
  have hdim_cod : Module.finrank F (I → F) = n - Dstar.card := by
    rw [Module.finrank_pi, ← Set.toFinset_card, htoFinset, Finset.card_compl, Fintype.card_prod,
      ZMod.card, ZMod.card, ← card_eq_mul_of_addEquiv T,
      card_abelianCheckPositions hqn hq₁ T hDstar hSuit hU]
  rw [isCheckPositions_iff, TauCeti.isInformationSet_def]
  exact ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdimC.trans hdim_cod.symm)).mp hinj⟩

/-- Under the hypotheses of `isCheckPositions_abelianCheckPositions`, for any primitive $n$-th
root of unity $\alpha \in E$, $T^{-1}(\Gamma(\mathcal{C}))$ is a set of check positions for
$\mathcal{C}^* = \mathrm{cyclicCodeOfDefiningSet}\ F\ \alpha\ D^*$. -/
theorem isCheckPositions_preimage_abelianCheckPositions [Field F] [Fintype F] [Field E]
    [Algebra F E] [NeZero n] [NeZero r₁] [NeZero r₂] (hqn : Nat.Coprime (Fintype.card F) n)
    (hq₁ : Nat.Coprime (Fintype.card F) r₁) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) {α : E}
    (hα : IsPrimitiveRoot α n) {Dstar Dbar U : Finset (ZMod n)}
    (hDstar : IsCyclotomicCosetClosed (Fintype.card F) n Dstar)
    (hSuit : IsSuitableRepresentatives (Fintype.card F) n r₁ r₂ T Dstar Dbar)
    (hU : IsEquivRepresentatives T Dbar U) :
    IsCheckPositions (cyclicCodeOfDefiningSet F α Dstar)
      (T ⁻¹' (abelianCheckPositions (Fintype.card F) n r₁ r₂ T Dbar U :
        Set (ZMod r₁ × ZMod r₂))) := by
  let u₁ := (isUnit_fst_one_addEquiv T).unit
  let u₂ := (isUnit_snd_one_addEquiv T).unit
  have hu₁ : (u₁ : ZMod r₁) = (T 1).1 := (isUnit_fst_one_addEquiv T).unit_spec
  have hu₂ : (u₂ : ZMod r₂) = (T 1).2 := (isUnit_snd_one_addEquiv T).unit_spec
  let w₁ : ZMod n := T.symm ((u₁⁻¹ : (ZMod r₁)ˣ), 0)
  let w₂ : ZMod n := T.symm (0, (u₂⁻¹ : (ZMod r₂)ˣ))
  let β₁ : E := α ^ w₁.val
  let β₂ : E := α ^ w₂.val
  have hw₁₂ : w₁ * ((T 1).1 ^ 2).val + w₂ * ((T 1).2 ^ 2).val = 1 := by
    apply T.injective
    rw [map_add, addEquiv_mul_natCast, addEquiv_mul_natCast, T.apply_symm_apply,
      T.apply_symm_apply]
    dsimp only
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, zero_mul, zero_mul, Prod.mk_add_mk,
      add_zero, zero_add, sq, sq, ← mul_assoc, ← mul_assoc, ← hu₁, ← hu₂, Units.inv_mul,
      Units.inv_mul, one_mul, one_mul, hu₁, hu₂, Prod.mk.eta]
  have hcomb : ∀ a : ZMod n, (combinedRoot T β₁ β₂) ^ a.val = α ^ a.val := fun a ↦ by
    have h1 : combinedRoot T β₁ β₂ = α ^ ((1 : ZMod n).val) := by
      rw [combinedRoot_def, pow_val_pow_eq_pow_val_mul_natCast hα.pow_eq_one w₁,
        pow_val_pow_eq_pow_val_mul_natCast hα.pow_eq_one w₂]
      have hmod :
          ((w₁ * ((T 1).1 ^ 2).val).val + (w₂ * ((T 1).2 ^ 2).val).val) % n =
            (1 : ZMod n).val := by
        rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hw₁₂]
      rw [← pow_add, ← Nat.div_add_mod
        ((w₁ * ((T 1).1 ^ 2).val).val + (w₂ * ((T 1).2 ^ 2).val).val) n, hmod, pow_add, pow_mul,
        hα.pow_eq_one, one_pow, one_mul]
    rw [h1, pow_val_pow_eq_pow_val_mul_natCast hα.pow_eq_one 1, one_mul, ZMod.natCast_zmod_val]
  have hβ₁ : IsPrimitiveRoot β₁ r₁ := (IsPrimitiveRoot.iff_def _ _).mpr ⟨by
    rw [pow_val_pow_eq_pow_val_mul_natCast hα.pow_eq_one w₁ r₁]
    have hw₁0 : w₁ * (r₁ : ZMod n) = 0 := T.injective (by
      rw [addEquiv_mul_natCast, T.apply_symm_apply, map_zero]; ext <;> simp)
    rw [hw₁0, ZMod.val_zero, pow_zero], fun k hk ↦ by
    rw [pow_val_pow_eq_pow_val_mul_natCast hα.pow_eq_one w₁ k] at hk
    have hT0 := congrArg (fun z ↦ (T z).1) (ZMod.val_injective n
      ((Nat.eq_zero_of_dvd_of_lt (hα.dvd_of_pow_eq_one _ hk) (ZMod.val_lt _)).trans
        ZMod.val_zero.symm))
    rw [addEquiv_mul_natCast, T.apply_symm_apply, map_zero, Prod.fst_zero] at hT0
    exact (ZMod.natCast_eq_zero_iff k r₁).mp ((Units.isUnit u₁⁻¹).mul_right_eq_zero.mp hT0)⟩
  have hβ₂ : IsPrimitiveRoot β₂ r₂ := (IsPrimitiveRoot.iff_def _ _).mpr ⟨by
    rw [pow_val_pow_eq_pow_val_mul_natCast hα.pow_eq_one w₂ r₂]
    have hw₂0 : w₂ * (r₂ : ZMod n) = 0 := T.injective (by
      rw [addEquiv_mul_natCast, T.apply_symm_apply, map_zero]; ext <;> simp)
    rw [hw₂0, ZMod.val_zero, pow_zero], fun k hk ↦ by
    rw [pow_val_pow_eq_pow_val_mul_natCast hα.pow_eq_one w₂ k] at hk
    have hT0 := congrArg (fun z ↦ (T z).2) (ZMod.val_injective n
      ((Nat.eq_zero_of_dvd_of_lt (hα.dvd_of_pow_eq_one _ hk) (ZMod.val_lt _)).trans
        ZMod.val_zero.symm))
    rw [addEquiv_mul_natCast, T.apply_symm_apply, map_zero, Prod.snd_zero] at hT0
    exact (ZMod.natCast_eq_zero_iff k r₂).mp ((Units.isUnit u₂⁻¹).mul_right_eq_zero.mp hT0)⟩
  have hC_eq :
      cyclicCodeOfDefiningSet F (combinedRoot T β₁ β₂) Dstar =
        cyclicCodeOfDefiningSet F α Dstar := by
    ext c
    simp [mem_cyclicCodeOfDefiningSet_iff, hcomb]
  have h1 := isCheckPositions_abelianCheckPositions (F := F) hqn hq₁ T hβ₁ hβ₂ hDstar hSuit hU
  rw [abelianCodeOfDefiningSet_eq_reindex_combinedRoot T hβ₁ hβ₂ Dstar, hC_eq] at h1
  have h2 := (isCheckPositions_reindex_iff (e := T.toEquiv)).mpr h1
  rwa [TauCeti.reindex_reindex, Equiv.self_trans_symm, TauCeti.reindex_refl] at h2

end InformationSetsSection

/-! ### 2. CRT root-inversion sharp repair and concrete counterexample -/

section RootInversionErratum

private lemma isPrimitiveRoot_zpow_factor {E : Type*} [Field E] {r₁ r₂ : ℕ} [NeZero r₁] [NeZero r₂]
    {α : E} (hα : IsPrimitiveRoot α (r₁ * r₂)) {η₁ η₂ : ℤ}
    (hbez : η₁ * r₁ + η₂ * r₂ = 1) :
    IsPrimitiveRoot (α ^ (η₂ * r₂)) r₁ := by
  have hr₁_pos : 0 < r₁ := NeZero.pos r₁
  have hr₂_pos : 0 < r₂ := NeZero.pos r₂
  have hn_pos : 0 < r₁ * r₂ := Nat.mul_pos hr₁_pos hr₂_pos
  have hα_ne : α ≠ 0 := hα.ne_zero hn_pos.ne'
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [← zpow_natCast, ← zpow_mul]
    have hexp : η₂ * (r₂ : ℤ) * (r₁ : ℤ) = (r₁ * r₂ : ℕ) * η₂ := by push_cast; ring
    rw [hexp, zpow_mul, zpow_natCast, hα.pow_eq_one, one_zpow]
  · rw [← zpow_natCast, ← zpow_mul, hα.zpow_eq_one_iff_dvd] at hk
    have hdvdZ : (r₁ : ℤ) * (r₂ : ℤ) ∣ η₂ * (r₂ : ℤ) * (k : ℤ) := by
      simpa [Nat.cast_mul, mul_assoc] using hk
    have hr₂_ne : (r₂ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hr₂_pos.ne'
    have hdvd_mul : (r₁ : ℤ) ∣ η₂ * (k : ℤ) := by
      rcases hdvdZ with ⟨t, ht⟩
      have ht' : ((r₂ : ℤ) * ((r₁ : ℤ) * t)) = (r₂ : ℤ) * (η₂ * (k : ℤ)) := by
        calc (r₂ : ℤ) * ((r₁ : ℤ) * t) = (r₁ : ℤ) * (r₂ : ℤ) * t := by ring
        _ = η₂ * (r₂ : ℤ) * (k : ℤ) := ht.symm
        _ = (r₂ : ℤ) * (η₂ * (k : ℤ)) := by ring
      exact ⟨t, (mul_left_cancel₀ hr₂_ne ht').symm⟩
    have hdvd_kZ : (r₁ : ℤ) ∣ (k : ℤ) := by
      have hk_eq : (k : ℤ) = (r₁ : ℤ) * ((k : ℤ) * η₁) + (r₂ : ℤ) * (η₂ * (k : ℤ)) := by
        calc (k : ℤ) = (k : ℤ) * (η₁ * (r₁ : ℤ) + η₂ * (r₂ : ℤ)) := by rw [hbez, mul_one]
        _ = (r₁ : ℤ) * ((k : ℤ) * η₁) + (r₂ : ℤ) * (η₂ * (k : ℤ)) := by ring
      rw [hk_eq]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hdvd_mul _)
    exact Int.natCast_dvd_natCast.mp hdvd_kZ

private lemma zmod_pow_natCast_eq_one_of_eq_one {E : Type*} [CommMonoid E] {r : ℕ} (hr : 0 < r)
    {β : E} (hβ : β ^ r = 1) {a b : ℕ} (hab : (a : ZMod r) = (b : ZMod r)) : β ^ a = β ^ b := by
  have : NeZero r := ⟨hr.ne'⟩
  have hmod : a % r = b % r := by
    rw [← ZMod.val_natCast, hab, ZMod.val_natCast]
  rw [← Nat.div_add_mod a r, pow_add, pow_mul, hβ, one_pow, one_mul,
    ← Nat.div_add_mod b r, pow_add, pow_mul, hβ, one_pow, one_mul, hmod]

/-- Sharp CRT root assignment: given $n = r_1 r_2$, Bezout coefficients
$\eta_1 r_1 + \eta_2 r_2 = 1$, a primitive $n$-th root of unity $\alpha \in E$,
$\alpha_1 = \alpha^{\eta_2 r_2}$, $\alpha_2 = \alpha^{\eta_1 r_1}$, and an isomorphism
$T : \mathbb{Z}_n \simeq_+ \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$ with
$T(1) = (\delta_1, \delta_2)$, setting
$\beta_1 = \alpha_1^{\delta_1^{-2}}$ and $\beta_2 = \alpha_2^{\delta_2^{-2}}$ produces primitive
$r_1$-th and $r_2$-th roots of unity with `combinedRoot T β₁ β₂ = α`, so that for every
$D^* \subseteq \mathbb{Z}_n$,
`abelianCodeOfDefiningSet F β₁ β₂ (T(D^*)) =`
`TauCeti.reindex (cyclicCodeOfDefiningSet F α Dstar) T⁻¹`. -/
theorem repaired_crt_roots {F E : Type*} [Field F] [Field E] [Algebra F E] {n r₁ r₂ : ℕ}
    [NeZero n] [NeZero r₁] [NeZero r₂] (hn : n = r₁ * r₂) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    {α : E} (hα : IsPrimitiveRoot α n) {η₁ η₂ : ℤ} (hbez : η₁ * r₁ + η₂ * r₂ = 1) :
    let α₁ : E := α ^ (η₂ * r₂)
    let α₂ : E := α ^ (η₁ * r₁)
    let d₁ : (ZMod r₁)ˣ := (isUnit_fst_one_addEquiv T).unit⁻¹
    let d₂ : (ZMod r₂)ˣ := (isUnit_snd_one_addEquiv T).unit⁻¹
    let β₁ : E := α₁ ^ ((d₁ ^ 2 : (ZMod r₁)ˣ) : ZMod r₁).val
    let β₂ : E := α₂ ^ ((d₂ ^ 2 : (ZMod r₂)ˣ) : ZMod r₂).val
    IsPrimitiveRoot α₁ r₁ ∧ IsPrimitiveRoot α₂ r₂ ∧
      IsPrimitiveRoot β₁ r₁ ∧ IsPrimitiveRoot β₂ r₂ ∧
      combinedRoot T β₁ β₂ = α ∧
      ∀ Dstar : Finset (ZMod n),
        abelianCodeOfDefiningSet F β₁ β₂ (Dstar.map T.toEquiv.toEmbedding) =
          TauCeti.reindex (cyclicCodeOfDefiningSet F α Dstar) T.toEquiv.symm := by
  have hα' : IsPrimitiveRoot α (r₁ * r₂) := hn ▸ hα
  have hα₁ : IsPrimitiveRoot (α ^ (η₂ * r₂)) r₁ := isPrimitiveRoot_zpow_factor hα' hbez
  have hbez' : η₂ * r₂ + η₁ * r₁ = 1 := by linarith
  have hα₂ : IsPrimitiveRoot (α ^ (η₁ * r₁)) r₂ :=
    isPrimitiveRoot_zpow_factor (mul_comm r₁ r₂ ▸ hα') hbez'
  let u₁ : (ZMod r₁)ˣ := (isUnit_fst_one_addEquiv T).unit
  let u₂ : (ZMod r₂)ˣ := (isUnit_snd_one_addEquiv T).unit
  let β₁ : E := (α ^ (η₂ * r₂)) ^ ((u₁⁻¹ ^ 2 : (ZMod r₁)ˣ) : ZMod r₁).val
  let β₂ : E := (α ^ (η₁ * r₁)) ^ ((u₂⁻¹ ^ 2 : (ZMod r₂)ˣ) : ZMod r₂).val
  have hcop₁ : Nat.Coprime ((u₁⁻¹ ^ 2 : (ZMod r₁)ˣ) : ZMod r₁).val r₁ :=
    ZMod.val_coe_unit_coprime (u₁⁻¹ ^ 2)
  have hcop₂ : Nat.Coprime ((u₂⁻¹ ^ 2 : (ZMod r₂)ˣ) : ZMod r₂).val r₂ :=
    ZMod.val_coe_unit_coprime (u₂⁻¹ ^ 2)
  have hβ₁ : IsPrimitiveRoot β₁ r₁ := hα₁.pow_of_coprime _ hcop₁
  have hβ₂ : IsPrimitiveRoot β₂ r₂ := hα₂.pow_of_coprime _ hcop₂
  have hcomb : combinedRoot T β₁ β₂ = α := by
    have hr₁_pos : 0 < r₁ := NeZero.pos r₁
    have hr₂_pos : 0 < r₂ := NeZero.pos r₂
    have hα_ne : α ≠ 0 := hα.ne_zero (NeZero.ne n)
    have hpow₁ : β₁ ^ ((T 1).1 ^ 2).val = α ^ (η₂ * r₂) := by
      dsimp only [β₁]
      rw [← pow_mul]
      conv_rhs => rw [← pow_one (α ^ (η₂ * r₂))]
      refine zmod_pow_natCast_eq_one_of_eq_one hr₁_pos hα₁.pow_eq_one ?_
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val,
        ← (isUnit_fst_one_addEquiv T).unit_spec, ← mul_pow, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_pow, Nat.cast_one]
    have hpow₂ : β₂ ^ ((T 1).2 ^ 2).val = α ^ (η₁ * r₁) := by
      dsimp only [β₂]
      rw [← pow_mul]
      conv_rhs => rw [← pow_one (α ^ (η₁ * r₁))]
      refine zmod_pow_natCast_eq_one_of_eq_one hr₂_pos hα₂.pow_eq_one ?_
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val,
        ← (isUnit_snd_one_addEquiv T).unit_spec, ← mul_pow, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_pow, Nat.cast_one]
    rw [combinedRoot_def, hpow₁, hpow₂, ← zpow_add₀ hα_ne]
    have hadd : η₂ * (r₂ : ℤ) + η₁ * (r₁ : ℤ) = 1 := by linarith
    rw [hadd, zpow_one]
  refine ⟨hα₁, hα₂, hβ₁, hβ₂, hcomb, fun Dstar ↦ ?_⟩
  rw [abelianCodeOfDefiningSet_eq_reindex_combinedRoot T hβ₁ hβ₂ Dstar, hcomb]

/-- Non-vacuity witness for `GaloisField 2 4`: there exists a primitive $15$-th root of unity in
$\mathrm{GaloisField}\ 2\ 4$. -/
theorem exists_isPrimitiveRoot_galoisField_two_four :
    ∃ α : GaloisField 2 4, IsPrimitiveRoot α 15 := by
  classical
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField 2 4)ˣ)
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hcardE : Nat.card (GaloisField 2 4) = 16 := by
    rw [GaloisField.card 2 4 (by decide)]
    norm_num
  have hcardU : Nat.card (GaloisField 2 4)ˣ = 15 := by
    rw [Nat.card_units, hcardE]
  have hord : orderOf u = 15 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, hcardU]
  refine ⟨(u : GaloisField 2 4), (IsPrimitiveRoot.iff_def _ _).mpr ⟨?_, fun k hk ↦ ?_⟩⟩
  · have hu15 : u ^ 15 = 1 := by rw [← hord, pow_orderOf_eq_one]
    simp only [← Units.val_pow_eq_pow_val, hu15, Units.val_one]
  · have hku : u ^ k = 1 := Units.val_injective (by simpa only [Units.val_pow_eq_pow_val])
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hku

/-- Explicit additive isomorphism $\mathbb{Z}_{15} \simeq_+ \mathbb{Z}_5 \times \mathbb{Z}_3$
sending $1 \mapsto (2, 1)$ used in `counterexample_printed_crt_roots`. -/
def counterexampleEquivCRT : ZMod 15 ≃+ ZMod 5 × ZMod 3 where
  toFun x := (2 * ZMod.castHom ⟨3, rfl⟩ (ZMod 5) x, ZMod.castHom ⟨5, rfl⟩ (ZMod 3) x)
  invFun p := 3 * (p.1.val : ZMod 15) + 10 * (p.2.val : ZMod 15)
  left_inv x := by revert x; decide
  right_inv p := by revert p; decide
  map_add' x y := by revert x y; decide

@[simp]
theorem counterexampleEquivCRT_one : counterexampleEquivCRT 1 = (2, 1) := by
  decide

/-- Disproof of the uninverted-exponent CRT root formula: over $F = \mathbb{F}_2$ (`ZMod 2`) and
$E = \mathrm{GaloisField}\ 2\ 4$, taking $n = 15 = 5 \cdot 3$, $\eta_1 = 2$, $\eta_2 = -3$
($\eta_1 r_1 + \eta_2 r_2 = 1$), $T : \mathbb{Z}_{15} \simeq_+ \mathbb{Z}_5 \times \mathbb{Z}_3$
with $T(1) = (\delta_1, \delta_2) = (2, 1)$, and $D^* = C_{15}(1) = \{1, 2, 4, 8\}$, for every
primitive $15$-th root of unity $\alpha \in E$, the roots
$(\beta_1, \beta_2) = (\alpha_1^{\delta_1^{-1}}, \alpha_2^{\delta_2^{-1}})$ are primitive
$5$-th and $3$-rd roots of unity, yet the abelian code with defining set $T(D^*)$ with respect to
$(\beta_1, \beta_2)$ is strictly unequal to the CRT image of
$\mathcal{C}^* = \mathrm{cyclicCodeOfDefiningSet}\ \mathbb{F}_2\ \alpha\ D^*$. -/
theorem counterexample_printed_crt_roots
    {α : GaloisField 2 4} (hα : IsPrimitiveRoot α 15) :
    let T := counterexampleEquivCRT
    let α₁ : GaloisField 2 4 := α ^ ((-3 : ℤ) * 3)
    let α₂ : GaloisField 2 4 := α ^ ((2 : ℤ) * 5)
    let d₁ : (ZMod 5)ˣ := (isUnit_fst_one_addEquiv T).unit⁻¹
    let d₂ : (ZMod 3)ˣ := (isUnit_snd_one_addEquiv T).unit⁻¹
    let β₁ : GaloisField 2 4 := α₁ ^ ((d₁ : (ZMod 5)ˣ) : ZMod 5).val
    let β₂ : GaloisField 2 4 := α₂ ^ ((d₂ : (ZMod 3)ˣ) : ZMod 3).val
    let Dstar : Finset (ZMod 15) := ZMod.cyclotomicCoset 15 2 1
    (2 : ℤ) * 5 + (-3 : ℤ) * 3 = 1 ∧
      T 1 = (2, 1) ∧
      IsPrimitiveRoot α₁ 5 ∧
      IsPrimitiveRoot α₂ 3 ∧
      IsPrimitiveRoot β₁ 5 ∧
      IsPrimitiveRoot β₂ 3 ∧
      IsCyclotomicCosetClosed 2 15 Dstar ∧
      abelianCodeOfDefiningSet (ZMod 2) β₁ β₂ (Dstar.map T.toEquiv.toEmbedding) ≠
        TauCeti.reindex (cyclicCodeOfDefiningSet (ZMod 2) α Dstar) T.toEquiv.symm := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let T := counterexampleEquivCRT
  have hT1 : T 1 = (2, 1) := counterexampleEquivCRT_one
  have hbez : (2 : ℤ) * 5 + (-3 : ℤ) * 3 = 1 := by decide
  have hα' : IsPrimitiveRoot α (5 * 3) := hα
  have hα₁ : IsPrimitiveRoot (α ^ ((-3 : ℤ) * 3)) 5 :=
    isPrimitiveRoot_zpow_factor hα' hbez
  have hbez' : (-3 : ℤ) * 3 + (2 : ℤ) * 5 = 1 := by decide
  have hα₂ : IsPrimitiveRoot (α ^ ((2 : ℤ) * 5)) 3 :=
    isPrimitiveRoot_zpow_factor (mul_comm 5 3 ▸ hα') hbez'
  let u₁ : (ZMod 5)ˣ := (isUnit_fst_one_addEquiv T).unit
  let u₂ : (ZMod 3)ˣ := (isUnit_snd_one_addEquiv T).unit
  let β₁ : GaloisField 2 4 := (α ^ ((-3 : ℤ) * 3)) ^ ((u₁⁻¹ : (ZMod 5)ˣ) : ZMod 5).val
  let β₂ : GaloisField 2 4 := (α ^ ((2 : ℤ) * 5)) ^ ((u₂⁻¹ : (ZMod 3)ˣ) : ZMod 3).val
  have hβ₁ : IsPrimitiveRoot β₁ 5 := hα₁.pow_of_coprime _ (ZMod.val_coe_unit_coprime u₁⁻¹)
  have hβ₂ : IsPrimitiveRoot β₂ 3 := hα₂.pow_of_coprime _ (ZMod.val_coe_unit_coprime u₂⁻¹)
  let Dstar : Finset (ZMod 15) := ZMod.cyclotomicCoset 15 2 1
  have hDstar : IsCyclotomicCosetClosed 2 15 Dstar := by
    rw [isCyclotomicCosetClosed_iff]
    intro a ha
    exact ZMod.mul_mem_cyclotomicCoset ha
  refine ⟨hbez, hT1, hα₁, hα₂, hβ₁, hβ₂, hDstar, ?_⟩
  intro hcode_eq
  have hre :
      TauCeti.reindex (abelianCodeOfDefiningSet (ZMod 2) β₁ β₂ (Dstar.map T.toEquiv.toEmbedding))
          T.toEquiv =
        cyclicCodeOfDefiningSet (ZMod 2) α Dstar := by
    rw [hcode_eq, TauCeti.reindex_reindex, Equiv.self_trans_symm, TauCeti.reindex_refl]
  rw [abelianCodeOfDefiningSet_eq_reindex_combinedRoot T hβ₁ hβ₂ Dstar,
    TauCeti.reindex_reindex, Equiv.self_trans_symm, TauCeti.reindex_refl] at hre
  have hu₁_val : ((u₁⁻¹ : (ZMod 5)ˣ) : ZMod 5).val = 3 := by
    have hu1 : (u₁ : ZMod 5) = 2 := ((isUnit_fst_one_addEquiv T).unit_spec).trans
      (congrArg Prod.fst hT1)
    have hinv : (u₁⁻¹ : (ZMod 5)ˣ) * u₁ = 1 := inv_mul_cancel u₁
    have hval := congrArg (fun x : (ZMod 5)ˣ ↦ (x : ZMod 5)) hinv
    rw [Units.val_mul, Units.val_one, hu1] at hval
    have hcases : ∀ y : ZMod 5, y * 2 = 1 → y.val = 3 := by decide
    exact hcases _ hval
  have hu₂_val : ((u₂⁻¹ : (ZMod 3)ˣ) : ZMod 3).val = 1 := by
    have hu2 : (u₂ : ZMod 3) = 1 := ((isUnit_snd_one_addEquiv T).unit_spec).trans
      (congrArg Prod.snd hT1)
    have hinv : (u₂⁻¹ : (ZMod 3)ˣ) * u₂ = 1 := inv_mul_cancel u₂
    have hval := congrArg (fun x : (ZMod 3)ˣ ↦ (x : ZMod 3)) hinv
    rw [Units.val_mul, Units.val_one, hu2, mul_one] at hval
    rw [hval, ZMod.val_one]
  have hT1_fst : ((T 1).1 ^ 2).val = 4 := by
    rw [hT1]; decide
  have hT1_snd : ((T 1).2 ^ 2).val = 1 := by
    rw [hT1]; decide
  have hα_ne : α ≠ 0 := hα.ne_zero (by decide)
  have hcomb7 : combinedRoot T β₁ β₂ = α ^ 7 := by
    dsimp only [combinedRoot, β₁, β₂]
    rw [hu₁_val, hu₂_val, hT1_fst, hT1_snd, ← zpow_natCast (α ^ ((-3 : ℤ) * 3)),
      ← zpow_natCast (α ^ ((2 : ℤ) * 5)), ← zpow_mul, ← zpow_mul, ← zpow_natCast,
      ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hα_ne]
    have hpow_mod :
        ((-3 : ℤ) * 3 * ((3 : ℕ) : ℤ) * ((4 : ℕ) : ℤ) +
            (2 : ℤ) * 5 * ((1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ)) =
          (-7 : ℤ) * 15 + 7 := by
      decide
    rw [hpow_mod, zpow_add₀ hα_ne, mul_comm (-7 : ℤ) 15, zpow_mul,
      show (15 : ℤ) = ((15 : ℕ) : ℤ) from rfl, zpow_natCast, hα.pow_eq_one, one_zpow, one_mul,
      show (7 : ℤ) = ((7 : ℕ) : ℤ) from rfl, zpow_natCast]
  rw [hcomb7] at hre
  let D7 : Finset (ZMod 15) := Dstar.image (fun a : ZMod 15 ↦ a * 7)
  have hD7_closed : IsCyclotomicCosetClosed 2 15 D7 := by
    rw [isCyclotomicCosetClosed_iff]
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨a * 2, isCyclotomicCosetClosed_iff.mp hDstar a ha, ?_⟩
    ring
  have hC7_eq :
      cyclicCodeOfDefiningSet (ZMod 2) (α ^ 7) Dstar =
        cyclicCodeOfDefiningSet (ZMod 2) α D7 := by
    have hpow : ∀ a : ZMod 15, (α ^ 7) ^ a.val = α ^ (a * (7 : ZMod 15)).val := fun a ↦ by
      rw [show (a * (7 : ZMod 15)).val = (a * ((7 : ℕ) : ZMod 15)).val from rfl,
        ← pow_val_pow_eq_pow_val_mul_natCast hα.pow_eq_one a 7, ← pow_mul, mul_comm 7 a.val,
        pow_mul]
    ext c
    simp only [mem_cyclicCodeOfDefiningSet_iff, D7, Finset.mem_image]
    constructor
    · rintro hc _ ⟨a, ha, rfl⟩
      rw [← hpow a]
      exact hc a ha
    · intro hc a ha
      rw [hpow a]
      exact hc (a * 7) ⟨a, ha, rfl⟩
  rw [hC7_eq] at hre
  have hcop215 : Nat.Coprime (Fintype.card (ZMod 2)) 15 := by decide
  have hdef_eq := congrArg (cyclicDefiningSet α) hre
  rw [cyclicDefiningSet_cyclicCodeOfDefiningSet hcop215 hα D7 hD7_closed,
    cyclicDefiningSet_cyclicCodeOfDefiningSet hcop215 hα Dstar hDstar] at hdef_eq
  have h7_D7 : (7 : ZMod 15) ∈ D7 :=
    Finset.mem_image.mpr ⟨1, ZMod.self_mem_cyclotomicCoset 15 2 1, one_mul 7⟩
  have h7_Dstar : (7 : ZMod 15) ∈ Dstar := by
    have hmem : (7 : ZMod 15) ∈ (D7 : Set (ZMod 15)) := Finset.mem_coe.mpr h7_D7
    rw [hdef_eq] at hmem
    exact Finset.mem_coe.mp hmem
  obtain ⟨i, hi⟩ := ZMod.mem_cyclotomicCoset.mp h7_Dstar
  rw [one_mul, ← Nat.mod_add_div i 4, pow_add, pow_mul,
    (by decide : ((2 : ℕ) : ZMod 15) ^ 4 = 1), one_pow, mul_one] at hi
  have hlt : i % 4 < 4 := Nat.mod_lt i (by decide)
  interval_cases i % 4 <;> revert hi <;> decide

end RootInversionErratum

end Papers.arxiv_2401_16911
