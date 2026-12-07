module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Rarovskii, "Non-invertible
   quasihomogeneous singularities and their Landau-Ginzburg orbifolds", arXiv:2405.17091,
   https://arxiv.org/abs/2405.17091v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17091.OrbifoldEquivalence

import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Direct $(\mathbb{Z}/2\mathbb{Z})^k$ Crepant Toric Fan and Chart Smoothness

Supporting infrastructure for Remark 31 (`main.tex`, lines 966–968) of Anton Rarovskii,
*Non-invertible quasihomogeneous singularities and their Landau--Ginzburg orbifolds*
(`arXiv:2405.17091v2`, updated 2025-07-18), constructing the $2^k$-chart projective crepant
toric fan resolving $\mathbb{C}^{n+k} / (\mathbb{Z}/2\mathbb{Z})^k$ for $k$ disjoint pairs
`(Fin.castAdd k (t r), Fin.natAdd n r)`, closed-form chart pullbacks, and smoothness of every
chart $\alpha \neq 0$.

## Main declarations

- `multiHalveCoord`, `multiHalveCoord_add`: simultaneous coordinate halving on `Fin k → Fin n`.
- `multiLeafQuadSignAction`, `multiLeafQuadSignAction_injective`,
  `multiLeafQuadSignAction_det_eq_one`: faithful diagonal $(\mathbb{Z}/2\mathbb{Z})^k$ action in
  $\mathrm{SL}_{n+k}(\mathbb{C})$.
- `multiLeafQuadFan`: $2^k$-chart `CrepantToricFan (multiLeafQuadSignAction t)`.
- `chartPullback_zero_multiLeafQuadFan_rename_add_sum_sq`,
  `chartPullback_nonzero_multiLeafQuadFan_no_critical_points`,
  `rescale_multiLeafQuadSignAction_rename_add_sum_sq`.
-/

public section

namespace Papers.arxiv_2405_17091

open MvPolynomial RingTheory.MatrixFactorization

section MultiHalve

/-- Multi-coordinate halving over all leaves `t 0, ..., t (k - 1)` simultaneously. -/
noncomputable def multiHalveCoord {R : Type*} [CommSemiring R] {n : ℕ} :
    ∀ {k : ℕ} (_t : Fin k → Fin n), MvPolynomial (Fin n) R → MvPolynomial (Fin n) R
  | 0, _, p => p
  | _ + 1, t, p => halveCoord (t (Fin.last _)) (multiHalveCoord (t ∘ Fin.castSucc) p)

/-- Base case of `multiHalveCoord`. -/
theorem multiHalveCoord_zero {R : Type*} [CommSemiring R] {n : ℕ}
    (t : Fin 0 → Fin n) (p : MvPolynomial (Fin n) R) : multiHalveCoord t p = p := by rfl

/-- Step case of `multiHalveCoord`. -/
theorem multiHalveCoord_succ {R : Type*} [CommSemiring R] {n k : ℕ}
    (t : Fin (k + 1) → Fin n) (p : MvPolynomial (Fin n) R) :
    multiHalveCoord t p = halveCoord (t (Fin.last k)) (multiHalveCoord (t ∘ Fin.castSucc) p) := by
  rfl

/-- Additivity of `multiHalveCoord`. -/
theorem multiHalveCoord_add {R : Type*} [CommSemiring R] {n : ℕ} :
    ∀ {k : ℕ} (t : Fin k → Fin n) (p q : MvPolynomial (Fin n) R),
      multiHalveCoord t (p + q) = multiHalveCoord t p + multiHalveCoord t q
  | 0, _, _, _ => rfl
  | _ + 1, t, p, q => by
    simp only [multiHalveCoord, multiHalveCoord_add (t ∘ Fin.castSucc) p q, halveCoord_add]

private lemma multiHalveCoord_support_exists {R : Type*} [CommSemiring R] {n : ℕ} :
    ∀ {k : ℕ} {t : Fin k → Fin n} (_ht_inj : Function.Injective t) (p : MvPolynomial (Fin n) R)
      {e : Fin n →₀ ℕ}, e ∈ (multiHalveCoord t p).support →
        ∃ d ∈ p.support, ∀ j : Fin n,
          e j = if ∃ r : Fin k, t r = j then d j / 2 else d j
  | 0, _, _, p, e, he => ⟨e, he, fun j ↦ by simp⟩
  | k + 1, t, ht_inj, p, e, he => by
    simp only [multiHalveCoord] at he
    obtain ⟨d₁, hd₁, hde⟩ := Finset.mem_image.mp (support_halveCoord_subset _ _ he)
    have ht'_inj : Function.Injective (t ∘ Fin.castSucc) :=
      ht_inj.comp (Fin.castSucc_injective k)
    obtain ⟨d₀, hd₀, hd₁_eq⟩ := multiHalveCoord_support_exists ht'_inj p hd₁
    refine ⟨d₀, hd₀, fun j ↦ ?_⟩
    rw [← hde, Finsupp.update_apply]
    by_cases hj : j = t (Fin.last k)
    · subst hj
      have hnot : ¬ ∃ r : Fin k, (t ∘ Fin.castSucc) r = t (Fin.last k) := by
        rintro ⟨r, hr⟩; exact Fin.castSucc_ne_last r (ht_inj hr)
      have hmem : ∃ r : Fin (k + 1), t r = t (Fin.last k) := ⟨Fin.last k, rfl⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hmem).elim),
        hd₁_eq (t (Fin.last k)), ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
    · have hiff : (∃ r : Fin (k + 1), t r = j) ↔ ∃ r : Fin k, (t ∘ Fin.castSucc) r = j :=
        ⟨fun ⟨r, hr⟩ ↦ Fin.lastCases (fun h ↦ absurd h.symm hj)
            (fun r' h ↦ ⟨r', h⟩) r hr,
         fun ⟨r, hr⟩ ↦ ⟨r.castSucc, hr⟩⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim), hd₁_eq j]; simp only [hiff]

private lemma multiHalveCoord_even_other {R : Type*} [CommSemiring R] {n : ℕ} :
    ∀ {k : ℕ} {t : Fin k → Fin n} (_ht_inj : Function.Injective t) {p : MvPolynomial (Fin n) R}
      {j : Fin n} (_hj : ∀ r : Fin k, t r ≠ j)
      (_heven : ∀ d ∈ p.support, Even (d j))
      {e : Fin n →₀ ℕ}, e ∈ (multiHalveCoord t p).support → Even (e j)
  | k, t, ht_inj, p, j, hj, heven, e, he => by
    obtain ⟨d, hd, hde⟩ := multiHalveCoord_support_exists ht_inj p he
    have hnot : ¬ ∃ r : Fin k, t r = j := fun ⟨r, hr⟩ ↦ hj r hr
    rw [hde j, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
    exact heven d hd

private lemma multiHalveCoord_aeval_sq {R : Type*} [CommSemiring R] {n : ℕ} :
    ∀ {k : ℕ} {t : Fin k → Fin n} (_ht_inj : Function.Injective t) {p : MvPolynomial (Fin n) R}
      (_heven : ∀ r : Fin k, ∀ d ∈ p.support, Even (d (t r))),
      aeval (fun j : Fin n ↦ if ∃ r : Fin k, t r = j then (X j : MvPolynomial (Fin n) R) ^ 2
          else X j) (multiHalveCoord t p) = p
  | 0, _, _, p, _ => by
    simp only [multiHalveCoord, IsEmpty.exists_iff, ↓reduceIte]
    conv_rhs => rw [← AlgHom.id_apply (R := R) p]
    exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun j ↦ by simp) p
  | k + 1, t, ht_inj, p, heven => by
    have ht'_inj : Function.Injective (t ∘ Fin.castSucc) :=
      ht_inj.comp (Fin.castSucc_injective k)
    have heven' : ∀ r : Fin k, ∀ d ∈ p.support, Even (d ((t ∘ Fin.castSucc) r)) :=
      fun r d hd ↦ heven r.castSucc d hd
    have hne : ∀ r : Fin k, (t ∘ Fin.castSucc) r ≠ t (Fin.last k) := fun r h ↦
      Fin.castSucc_ne_last r (ht_inj h)
    have heven_last : ∀ d ∈ (multiHalveCoord (t ∘ Fin.castSucc) p).support,
        Even (d (t (Fin.last k))) := fun d hd ↦
      multiHalveCoord_even_other ht'_inj hne (heven (Fin.last k)) hd
    have haev := aeval_sq_halveCoord heven_last
    have ih := multiHalveCoord_aeval_sq ht'_inj heven'
    rw [multiHalveCoord]
    conv_rhs => rw [← ih, ← haev, comp_aeval_apply]
    refine congrArg (fun φ ↦ aeval φ (halveCoord (t (Fin.last k))
        (multiHalveCoord (t ∘ Fin.castSucc) p))) (funext fun j ↦ ?_)
    by_cases hj : j = t (Fin.last k)
    · subst hj
      have hnot : ¬ ∃ r : Fin k, (t ∘ Fin.castSucc) r = t (Fin.last k) := by
        rintro ⟨r, hr⟩; exact hne r hr
      have hmem : ∃ r : Fin (k + 1), t r = t (Fin.last k) := ⟨Fin.last k, rfl⟩
      simp only [hmem, ↓reduceIte, map_pow, aeval_X, hnot]
    · have hiff : (∃ r : Fin (k + 1), t r = j) ↔ ∃ r : Fin k, (t ∘ Fin.castSucc) r = j :=
        ⟨fun ⟨r, hr⟩ ↦ Fin.lastCases (fun h ↦ absurd h.symm hj)
            (fun r' h ↦ ⟨r', h⟩) r hr,
         fun ⟨r, hr⟩ ↦ ⟨r.castSucc, hr⟩⟩
      simp [hj, hiff]

end MultiHalve

section MultiLeafActionAndFan

/-- The $(\mathbb{Z}/2\mathbb{Z})^k$ sign action on `Fin (n + k)` where the $r$-th factor flips
coordinates `Fin.castAdd k (t r)` and `Fin.natAdd n r`. -/
def multiLeafQuadSignAction {n k : ℕ} (t : Fin k → Fin n) :
    (Fin k → Multiplicative (ZMod 2)) →* (Fin (n + k) → ℂˣ) where
  toFun g i := ∏ r : Fin k, a1SignAction (Fin.castAdd k (t r)) (Fin.natAdd n r) (g r) i
  map_one' := by ext i; simp
  map_mul' g h := by
    ext i
    simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

/-- Definitional expansion of `multiLeafQuadSignAction`. -/
theorem multiLeafQuadSignAction_def {n k : ℕ} (t : Fin k → Fin n) :
    (multiLeafQuadSignAction t : (Fin k → Multiplicative (ZMod 2)) → (Fin (n + k) → ℂˣ)) =
      fun g i ↦ ∏ r : Fin k, a1SignAction (Fin.castAdd k (t r)) (Fin.natAdd n r) (g r) i := by
  rfl

private lemma castAdd_ne_natAdd {n k : ℕ} (j : Fin n) (r : Fin k) :
    Fin.castAdd k j ≠ Fin.natAdd n r := fun h ↦ by
  have hv := congrArg Fin.val h; rw [Fin.val_castAdd, Fin.val_natAdd] at hv
  have := j.isLt; omega

private lemma castAdd_t_ne_natAdd {n k : ℕ} (t : Fin k → Fin n) (r₁ r₂ : Fin k) :
    Fin.castAdd k (t r₁) ≠ Fin.natAdd n r₂ :=
  castAdd_ne_natAdd (t r₁) r₂

private lemma natAdd_injective {n k : ℕ} :
    Function.Injective (Fin.natAdd n : Fin k → Fin (n + k)) :=
  fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private lemma multiLeafQuadSignAction_mulSingle {n k : ℕ} (t : Fin k → Fin n)
    (r₀ : Fin k) (u : Multiplicative (ZMod 2)) (i : Fin (n + k)) :
    multiLeafQuadSignAction t (Pi.mulSingle r₀ u) i =
      a1SignAction (Fin.castAdd k (t r₀)) (Fin.natAdd n r₀) u i := by
  classical
  change (∏ r : Fin k,
      a1SignAction (Fin.castAdd k (t r)) (Fin.natAdd n r)
        ((Pi.mulSingle r₀ u : Fin k → Multiplicative (ZMod 2)) r) i) = _
  rw [Finset.prod_eq_single r₀ (fun r _ hr ↦ by simp [Pi.mulSingle_eq_of_ne hr])
    (fun h ↦ absurd (Finset.mem_univ r₀) h), Pi.mulSingle_eq_same]

private lemma multiLeafQuadSignAction_apply_natAdd {n k : ℕ} (t : Fin k → Fin n)
    (g : Fin k → Multiplicative (ZMod 2)) (r₀ : Fin k) :
    multiLeafQuadSignAction t g (Fin.natAdd n r₀) = if g r₀ = 1 then 1 else -1 := by
  change (∏ r : Fin k,
      a1SignAction (Fin.castAdd k (t r)) (Fin.natAdd n r) (g r) (Fin.natAdd n r₀)) = _
  rw [Finset.prod_eq_single r₀]
  · apply Units.ext; simp [a1SignAction_apply]
  · intro r _ hr
    have hne1 := (castAdd_t_ne_natAdd t r r₀).symm
    have hne2 : Fin.natAdd n r₀ ≠ Fin.natAdd n r := fun h ↦ hr (Fin.ext (by
      have hv := congrArg Fin.val h; rw [Fin.val_natAdd, Fin.val_natAdd] at hv; omega))
    apply Units.ext; simp [a1SignAction_apply, hne1, hne2]
  · intro h; exact absurd (Finset.mem_univ r₀) h

/-- `multiLeafQuadSignAction t` is faithful (`Function.Injective`). -/
theorem multiLeafQuadSignAction_injective {n k : ℕ} (t : Fin k → Fin n) :
    Function.Injective (multiLeafQuadSignAction t) := by
  intro g h hgh; funext r
  have hr := congrFun (congrArg (fun f i ↦ (f i : ℂ)) hgh) (Fin.natAdd n r)
  rw [multiLeafQuadSignAction_apply_natAdd, multiLeafQuadSignAction_apply_natAdd] at hr
  have ha : g r = 1 ∨ g r = Multiplicative.ofAdd 1 := by generalize g r = u; revert u; decide
  have hb : h r = 1 ∨ h r = Multiplicative.ofAdd 1 := by generalize h r = u; revert u; decide
  rcases ha with hgr | hgr <;> rcases hb with hhr | hhr <;>
    simp_all [show (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 by decide] <;> norm_num at hr

/-- `multiLeafQuadSignAction t` lands in $\mathrm{SL}_{n+k}(\mathbb{C})$. -/
theorem multiLeafQuadSignAction_det_eq_one {n k : ℕ} (t : Fin k → Fin n)
    (g : Fin k → Multiplicative (ZMod 2)) :
    ∏ i : Fin (n + k), (multiLeafQuadSignAction t g i : ℂ) = 1 := by
  simp only [multiLeafQuadSignAction, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_prod]
  rw [Finset.prod_comm]
  exact Finset.prod_eq_one fun r _ ↦ a1SignAction_det_eq_one (castAdd_t_ne_natAdd t r r) (g r)

private lemma finset_prod_zpow_complex {α : Type*} (s : Finset α) (f : α → ℂ) (z : ℤ) :
    (∏ a ∈ s, f a) ^ z = ∏ a ∈ s, f a ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ih]

private lemma mem_invMonomialLattice_multiLeafQuadSignAction_iff {n k : ℕ} (t : Fin k → Fin n)
    {m : Fin (n + k) → ℤ} :
    m ∈ invMonomialLattice (multiLeafQuadSignAction t) ↔
      ∀ r : Fin k, 2 ∣ m (Fin.castAdd k (t r)) + m (Fin.natAdd n r) := by
  constructor
  · intro hm r
    refine (mem_invMonomialLattice_a1SignAction_iff (castAdd_t_ne_natAdd t r r)).mp ?_
    rw [mem_invMonomialLattice_iff]
    intro u
    have hu : u = 1 ∨ u = Multiplicative.ofAdd 1 := by revert u; decide
    rcases hu with rfl | rfl
    · simp
    · simpa [multiLeafQuadSignAction_mulSingle] using
        (mem_invMonomialLattice_iff.mp hm) (Pi.mulSingle r (Multiplicative.ofAdd 1))
  · intro hm
    rw [mem_invMonomialLattice_iff]; intro g
    have h1 : ∀ r : Fin k,
        ∏ i : Fin (n + k),
          (a1SignAction (Fin.castAdd k (t r)) (Fin.natAdd n r) (g r) i : ℂ) ^ m i = 1 :=
      fun r ↦ mem_invMonomialLattice_iff.mp
        ((mem_invMonomialLattice_a1SignAction_iff (castAdd_t_ne_natAdd t r r)).mpr (hm r)) (g r)
    calc ∏ i : Fin (n + k), (multiLeafQuadSignAction t g i : ℂ) ^ m i
        = ∏ i : Fin (n + k), ∏ r : Fin k,
            (a1SignAction (Fin.castAdd k (t r)) (Fin.natAdd n r) (g r) i : ℂ) ^ m i :=
          Finset.prod_congr rfl fun i _ ↦ by
            simp only [multiLeafQuadSignAction, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_prod,
              finset_prod_zpow_complex]
      _ = ∏ r : Fin k, ∏ i : Fin (n + k),
            (a1SignAction (Fin.castAdd k (t r)) (Fin.natAdd n r) (g r) i : ℂ) ^ m i :=
          Finset.prod_comm
      _ = 1 := Finset.prod_eq_one fun r _ ↦ h1 r

private def finToBits : ∀ {k : ℕ}, Fin (2 ^ k) → Fin k → Bool
  | 0, _ => Fin.elim0
  | k + 1, α => fun r ↦
    Fin.cases (α.val % 2 == 1)
      (fun r' ↦ finToBits ⟨α.val / 2,
        Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ']; exact α.isLt)⟩ r') r

private def bitsToFin : ∀ {k : ℕ}, (Fin k → Bool) → Fin (2 ^ k)
  | 0, _ => 0
  | k + 1, b =>
    let sub := bitsToFin (b ∘ Fin.succ)
    ⟨2 * sub.val + if b 0 then 1 else 0, by
      have h := sub.isLt; rw [Nat.pow_succ']; split_ifs <;> omega⟩

private lemma finToBits_zero : ∀ {k : ℕ} (r : Fin k), finToBits (0 : Fin (2 ^ k)) r = false
  | 0, r => Fin.elim0 r
  | k + 1, r => by
    refine Fin.cases ?_ (fun r' ↦ ?_) r
    · simp [finToBits]
    · simpa [finToBits] using finToBits_zero r'

private lemma finToBits_bitsToFin : ∀ {k : ℕ} (b : Fin k → Bool) (r : Fin k),
    finToBits (bitsToFin b) r = b r
  | 0, _, r => Fin.elim0 r
  | k + 1, b, r => by
    refine Fin.cases ?_ (fun r' ↦ ?_) r
    · simp only [finToBits, bitsToFin, Fin.cases_zero]
      cases b 0 <;> simp
    · simp only [finToBits, bitsToFin, Fin.cases_succ]
      have hdiv : (2 * (bitsToFin (b ∘ Fin.succ)).val + if b 0 then 1 else 0) / 2 =
          (bitsToFin (b ∘ Fin.succ)).val := by split_ifs <;> omega
      have harg : (⟨(2 * (bitsToFin (b ∘ Fin.succ)).val + if b 0 then 1 else 0) / 2,
          Nat.div_lt_of_lt_mul (by
            have h := (bitsToFin (b ∘ Fin.succ)).isLt
            split_ifs <;> omega)⟩ : Fin (2 ^ k)) =
          bitsToFin (b ∘ Fin.succ) := Fin.ext hdiv
      rw [harg]; exact finToBits_bitsToFin (b ∘ Fin.succ) r'

private lemma finToBits_inj : ∀ {k : ℕ} {α β : Fin (2 ^ k)},
    (∀ r : Fin k, finToBits α r = finToBits β r) → α = β
  | 0, α, β, _ => Fin.ext (by have hα := α.isLt; have hβ := β.isLt; norm_num at hα hβ; omega)
  | k + 1, α, β, h => by
    have h0 := h 0
    simp only [finToBits, Fin.cases_zero] at h0
    have hmod : α.val % 2 = β.val % 2 := by
      have ha : α.val % 2 = 0 ∨ α.val % 2 = 1 := by omega
      have hb : β.val % 2 = 0 ∨ β.val % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all
    have hdiv := finToBits_inj (k := k)
      (α := ⟨α.val / 2, Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ']; exact α.isLt)⟩)
      (β := ⟨β.val / 2, Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ']; exact β.isLt)⟩)
      fun r' ↦ by simpa [finToBits] using h r'.succ
    have hdiv_val := congrArg Fin.val hdiv
    dsimp at hdiv_val
    exact Fin.ext (by omega)

private lemma exists_finToBits_eq_true_of_ne_zero {k : ℕ} {α : Fin (2 ^ k)} (hα : α ≠ 0) :
    ∃ r : Fin k, finToBits α r = true := by
  by_contra hall; push Not at hall
  exact hα (finToBits_inj fun r ↦ by
    rw [finToBits_zero]; exact Bool.eq_false_iff.mpr (hall r))

private def halfRay {m : ℕ} (a b : Fin m) : Fin m → ℚ :=
  fun i ↦ if i = a ∨ i = b then 1 / 2 else 0
private lemma halfRay_comm {m : ℕ} (a b : Fin m) : halfRay a b = halfRay b a := by
  ext i; simp [halfRay, or_comm]
private def basisRay {m : ℕ} (j : Fin m) : Fin m → ℚ := fun i ↦ if i = j then 1 else 0
private def pairRay {m : ℕ} (a b j : Fin m) : Fin m → ℚ :=
  if j = a then halfRay a b else basisRay j
private lemma pairRay_eq_zero_of_ne {m : ℕ} {a b j i : Fin m}
    (hj : j = a ∨ j = b) (hia : i ≠ a) (hib : i ≠ b) : pairRay a b j i = 0 := by
  rcases hj with rfl | rfl <;>
    (dsimp only [pairRay]; split_ifs <;> simp [halfRay, basisRay, hia, hib])

private lemma block_idx_unique {n k : ℕ} {t : Fin k → Fin n} (ht_inj : Function.Injective t)
    {j : Fin (n + k)} {r₁ r₂ : Fin k}
    (h₁ : j = Fin.castAdd k (t r₁) ∨ j = Fin.natAdd n r₁)
    (h₂ : j = Fin.castAdd k (t r₂) ∨ j = Fin.natAdd n r₂) : r₁ = r₂ := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with h2 | h2
  · exact ht_inj (Fin.castAdd_injective n k h2)
  · exfalso; have hv := congrArg Fin.val h2
    rw [Fin.val_castAdd, Fin.val_natAdd] at hv; have := (t r₁).isLt; omega
  · exfalso; have hv := congrArg Fin.val h2
    rw [Fin.val_natAdd, Fin.val_castAdd] at hv; have := (t r₂).isLt; omega
  · exact Fin.ext (by have hv := congrArg Fin.val h2; simp only [Fin.val_natAdd] at hv; omega)

private lemma choose_block_idx {n k : ℕ} {t : Fin k → Fin n} (ht_inj : Function.Injective t)
    {j : Fin (n + k)} (h : ∃ r : Fin k, j = Fin.castAdd k (t r) ∨ j = Fin.natAdd n r)
    {r : Fin k} (hr : j = Fin.castAdd k (t r) ∨ j = Fin.natAdd n r) :
    Classical.choose h = r :=
  block_idx_unique ht_inj (Classical.choose_spec h) hr

private noncomputable def multiLeafRay {n k : ℕ} (t : Fin k → Fin n) (α : Fin (2 ^ k))
    (j : Fin (n + k)) : Fin (n + k) → ℚ := by
  classical
  exact if h : ∃ r : Fin k, j = Fin.castAdd k (t r) ∨ j = Fin.natAdd n r then
    let r := Classical.choose h
    if finToBits α r then pairRay (Fin.natAdd n r) (Fin.castAdd k (t r)) j
    else pairRay (Fin.castAdd k (t r)) (Fin.natAdd n r) j
  else basisRay j

private noncomputable def multiLeafSupportFun {n k : ℕ} (t : Fin k → Fin n) (α : Fin (2 ^ k))
    (i : Fin (n + k)) : ℚ := by
  classical
  exact if h : ∃ r : Fin k, i = Fin.castAdd k (t r) ∨ i = Fin.natAdd n r then
    let r := Classical.choose h
    if finToBits α r then (if i = Fin.castAdd k (t r) then -2 else 0)
    else (if i = Fin.natAdd n r then -2 else 0)
  else 0

private lemma multiLeafRay_of_mem {n k : ℕ} {t : Fin k → Fin n} (ht_inj : Function.Injective t)
    (α : Fin (2 ^ k)) {j : Fin (n + k)} {r : Fin k}
    (hr : j = Fin.castAdd k (t r) ∨ j = Fin.natAdd n r) :
    multiLeafRay t α j =
      if finToBits α r then pairRay (Fin.natAdd n r) (Fin.castAdd k (t r)) j
      else pairRay (Fin.castAdd k (t r)) (Fin.natAdd n r) j := by
  classical
  have hex : ∃ r' : Fin k, j = Fin.castAdd k (t r') ∨ j = Fin.natAdd n r' := ⟨r, hr⟩
  simp only [multiLeafRay, hex, ↓reduceDIte, choose_block_idx ht_inj hex hr]

private lemma multiLeafRay_of_mem_eq_zero {n k : ℕ} {t : Fin k → Fin n}
    (ht_inj : Function.Injective t) (α : Fin (2 ^ k)) {r' : Fin k} {l x : Fin (n + k)}
    (hl : l = Fin.castAdd k (t r') ∨ l = Fin.natAdd n r')
    (hx1 : x ≠ Fin.castAdd k (t r')) (hx2 : x ≠ Fin.natAdd n r') :
    multiLeafRay t α l x = 0 := by
  rw [multiLeafRay_of_mem ht_inj α hl]
  cases finToBits α r'
  · exact pairRay_eq_zero_of_ne hl hx1 hx2
  · exact pairRay_eq_zero_of_ne hl.symm hx2 hx1

private lemma multiLeafRay_of_notMem {n k : ℕ} (t : Fin k → Fin n) (α : Fin (2 ^ k))
    {j : Fin (n + k)} (hn : ¬ ∃ r : Fin k, j = Fin.castAdd k (t r) ∨ j = Fin.natAdd n r) :
    multiLeafRay t α j = basisRay j := by
  classical
  simp only [multiLeafRay, hn, ↓reduceDIte]

private lemma multiLeafSupportFun_of_mem {n k : ℕ} {t : Fin k → Fin n}
    (ht_inj : Function.Injective t) (α : Fin (2 ^ k)) {i : Fin (n + k)} {r : Fin k}
    (hr : i = Fin.castAdd k (t r) ∨ i = Fin.natAdd n r) :
    multiLeafSupportFun t α i =
      if finToBits α r then (if i = Fin.castAdd k (t r) then -2 else 0)
      else (if i = Fin.natAdd n r then -2 else 0) := by
  classical
  have hex : ∃ r' : Fin k, i = Fin.castAdd k (t r') ∨ i = Fin.natAdd n r' := ⟨r, hr⟩
  simp only [multiLeafSupportFun, hex, ↓reduceDIte, choose_block_idx ht_inj hex hr]

private lemma multiLeafSupportFun_of_notMem {n k : ℕ} (t : Fin k → Fin n) (α : Fin (2 ^ k))
    {i : Fin (n + k)} (hn : ¬ ∃ r : Fin k, i = Fin.castAdd k (t r) ∨ i = Fin.natAdd n r) :
    multiLeafSupportFun t α i = 0 := by
  classical
  simp only [multiLeafSupportFun, hn, ↓reduceDIte]

private lemma multiLeafRay_sum_pair {n k : ℕ} {t : Fin k → Fin n}
    (ht_inj : Function.Injective t) (α : Fin (2 ^ k)) {j : Fin (n + k)} {r : Fin k}
    (hr : j = Fin.castAdd k (t r) ∨ j = Fin.natAdd n r) (f : Fin (n + k) → ℚ) :
    ∑ i : Fin (n + k), f i * multiLeafRay t α j i =
      f (Fin.castAdd k (t r)) * multiLeafRay t α j (Fin.castAdd k (t r)) +
        f (Fin.natAdd n r) * multiLeafRay t α j (Fin.natAdd n r) := by
  have hne := castAdd_t_ne_natAdd t r r
  have hsupp : ∀ i : Fin (n + k), i ≠ Fin.castAdd k (t r) → i ≠ Fin.natAdd n r →
      f i * multiLeafRay t α j i = 0 := fun i hi0 hi1 ↦ by
    rw [multiLeafRay_of_mem ht_inj α hr]
    rcases hr with rfl | rfl <;> split_ifs <;>
      simp [pairRay, halfRay, basisRay, hi0, hi1, hne, hne.symm]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.castAdd k (t r))),
    ← Finset.add_sum_erase (Finset.univ.erase _) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase (Fin.castAdd k (t r))).erase (Fin.natAdd n r),
      f i * multiLeafRay t α j i = 0 :=
    Finset.sum_eq_zero fun i hi ↦
      hsupp i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  rw [hrest, add_zero]

private lemma multiLeafRay_sum_basis {n k : ℕ} (t : Fin k → Fin n) (α : Fin (2 ^ k))
    {j : Fin (n + k)} (hn : ¬ ∃ r : Fin k, j = Fin.castAdd k (t r) ∨ j = Fin.natAdd n r)
    (f : Fin (n + k) → ℚ) :
    ∑ i : Fin (n + k), f i * multiLeafRay t α j i = f j := by
  rw [multiLeafRay_of_notMem t α hn,
    Finset.sum_eq_single j (fun i _ hij ↦ by simp [basisRay, hij]) (by simp)]
  simp [basisRay]

/-- Projective crepant toric fan resolving $\mathbb{C}^{n+k} / (\mathbb{Z}/2\mathbb{Z})^k$
under `multiLeafQuadSignAction t` into $2^k$ smooth unimodular charts. -/
noncomputable def multiLeafQuadFan {n k : ℕ} (t : Fin k → Fin n) (ht_inj : Function.Injective t) :
    CrepantToricFan (multiLeafQuadSignAction t) where
  numCharts := 2 ^ k
  ray α j := multiLeafRay t α j
  ray_nonneg α j i := by
    by_cases hj : ∃ r : Fin k, j = Fin.castAdd k (t r) ∨ j = Fin.natAdd n r
    · obtain ⟨r, hr⟩ := hj; rw [multiLeafRay_of_mem ht_inj α hr]
      split_ifs <;> dsimp only [pairRay] <;> split_ifs <;>
        dsimp only [halfRay, basisRay] <;> split_ifs <;> norm_num
    · rw [multiLeafRay_of_notMem t α hj]; dsimp only [basisRay]; split_ifs <;> norm_num
  ray_crepant α j := by
    by_cases hj : ∃ r : Fin k, j = Fin.castAdd k (t r) ∨ j = Fin.natAdd n r
    · obtain ⟨r, hr⟩ := hj
      simpa using (multiLeafRay_sum_pair ht_inj α hr (fun _ ↦ 1)).trans (by
        have hne := castAdd_t_ne_natAdd t r r
        rw [multiLeafRay_of_mem ht_inj α hr]
        rcases hr with rfl | rfl <;> split_ifs <;>
          simp [pairRay, halfRay, basisRay, hne, hne.symm] <;> norm_num)
    · simpa using multiLeafRay_sum_basis t α hj (fun _ ↦ 1)
  ray_mem_lattice α j := by
    rw [mem_dualRayLattice_iff]; intro m hm
    have hm_even := (mem_invMonomialLattice_multiLeafQuadSignAction_iff t).mp hm
    by_cases hj : ∃ r : Fin k, j = Fin.castAdd k (t r) ∨ j = Fin.natAdd n r
    · obtain ⟨r, hr⟩ := hj
      obtain ⟨d, hd⟩ := hm_even r
      have hsum := multiLeafRay_sum_pair ht_inj α hr (fun i ↦ (m i : ℚ))
      have hne := castAdd_t_ne_natAdd t r r
      have hq : (m (Fin.castAdd k (t r)) : ℚ) + (m (Fin.natAdd n r) : ℚ) = 2 * (d : ℚ) := by
        exact_mod_cast hd
      rw [hsum, multiLeafRay_of_mem ht_inj α hr]
      rcases hr with rfl | rfl <;> by_cases hb : finToBits α r = true
      · exact ⟨m (Fin.castAdd k (t r)), by simp [hb, pairRay, basisRay, hne, hne.symm]⟩
      · exact ⟨d, by simp [hb, pairRay, halfRay]; linarith⟩
      · exact ⟨d, by simp [hb, pairRay, halfRay]; linarith⟩
      · exact ⟨m (Fin.natAdd n r), by simp [hb, pairRay, basisRay, hne, hne.symm]⟩
    · refine ⟨m j, ?_⟩; exact multiLeafRay_sum_basis t α hj (fun i ↦ (m i : ℚ))
  unimodular α := by
    classical
    let B : Matrix (Fin (n + k)) (Fin (n + k)) ℤ := Matrix.of fun j i ↦
      if h : ∃ r : Fin k, j = Fin.castAdd k (t r) ∨ j = Fin.natAdd n r then
        let r := Classical.choose h
        let a := if finToBits α r then Fin.natAdd n r else Fin.castAdd k (t r)
        let b := if finToBits α r then Fin.castAdd k (t r) else Fin.natAdd n r
        if j = a then (if i = a then 2 else 0)
        else ((if i = b then 1 else 0) - (if i = a then 1 else 0))
      else (if i = j then 1 else 0)
    refine ⟨B, fun j ↦ (mem_invMonomialLattice_multiLeafQuadSignAction_iff t).mpr fun r ↦ ?_,
        fun j l ↦ ?_⟩
    · by_cases hj : ∃ r' : Fin k, j = Fin.castAdd k (t r') ∨ j = Fin.natAdd n r'
      · obtain ⟨r', hr'⟩ := hj
        have hex : ∃ s : Fin k, j = Fin.castAdd k (t s) ∨ j = Fin.natAdd n s := ⟨r', hr'⟩
        have hch : Classical.choose hex = r' := choose_block_idx ht_inj hex hr'
        by_cases hrr' : r = r'
        · rcases hrr' with rfl
          have hne' := castAdd_t_ne_natAdd t r r
          simp only [B, Matrix.of_apply, hex, ↓reduceDIte, hch]
          cases finToBits α r <;> rcases hr' with rfl | rfl <;> simp [hne', hne'.symm]
        · have hne00 : Fin.castAdd k (t r) ≠ Fin.castAdd k (t r') := fun h ↦
            hrr' (ht_inj (Fin.castAdd_injective n k h))
          have hne11 : Fin.natAdd n r ≠ Fin.natAdd n r' := fun h ↦ hrr' (natAdd_injective h)
          have hne01 := castAdd_t_ne_natAdd t r r'
          have hne10 := (castAdd_t_ne_natAdd t r' r).symm
          simp only [B, Matrix.of_apply, hex, ↓reduceDIte, hch]
          cases finToBits α r' <;> rcases hr' with rfl | rfl <;>
            simp [hne00, hne11, hne01, hne10]
      · have hne0 : Fin.castAdd k (t r) ≠ j := fun h ↦ hj ⟨r, Or.inl h.symm⟩
        have hne1 : Fin.natAdd n r ≠ j := fun h ↦ hj ⟨r, Or.inr h.symm⟩
        simp [B, hj, ↓reduceDIte, hne0, hne1]
    · by_cases hl : ∃ r : Fin k, l = Fin.castAdd k (t r) ∨ l = Fin.natAdd n r
      · obtain ⟨r, hr⟩ := hl
        rw [multiLeafRay_sum_pair ht_inj α hr (fun i ↦ (B j i : ℚ))]
        by_cases hj : ∃ r' : Fin k, j = Fin.castAdd k (t r') ∨ j = Fin.natAdd n r'
        · obtain ⟨r', hr'⟩ := hj
          have hex : ∃ s : Fin k, j = Fin.castAdd k (t s) ∨ j = Fin.natAdd n s := ⟨r', hr'⟩
          have hch : Classical.choose hex = r' := choose_block_idx ht_inj hex hr'
          by_cases hrr' : r = r'
          · rcases hrr' with rfl
            have hne := castAdd_t_ne_natAdd t r r
            rw [multiLeafRay_of_mem ht_inj α hr]
            simp only [B, Matrix.of_apply, hex, ↓reduceDIte, hch]
            cases finToBits α r <;> rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl <;>
              simp [pairRay, halfRay, basisRay, hne, hne.symm]
          · have hjl : j ≠ l := fun h ↦ hrr' (block_idx_unique ht_inj hr (h ▸ hr'))
            have hne00 : Fin.castAdd k (t r) ≠ Fin.castAdd k (t r') := fun h ↦
              hrr' (ht_inj (Fin.castAdd_injective n k h))
            have hne11 : Fin.natAdd n r ≠ Fin.natAdd n r' := fun h ↦ hrr' (natAdd_injective h)
            have hne01 := castAdd_t_ne_natAdd t r r'
            have hne10 := (castAdd_t_ne_natAdd t r' r).symm
            rw [ite_eq_right_iff.mpr (fun h ↦ (hjl h).elim)]
            simp only [B, Matrix.of_apply, hex, ↓reduceDIte, hch]
            cases finToBits α r' <;> rcases hr' with rfl | rfl <;>
              simp [hne00, hne11, hne01, hne10]
        · have hjl : j ≠ l := fun h ↦ hj ⟨r, h ▸ hr⟩
          have hne0 : Fin.castAdd k (t r) ≠ j := fun h ↦ hj ⟨r, Or.inl h.symm⟩
          have hne1 : Fin.natAdd n r ≠ j := fun h ↦ hj ⟨r, Or.inr h.symm⟩
          rw [ite_eq_right_iff.mpr (fun h ↦ (hjl h).elim)]
          simp [B, hj, ↓reduceDIte, hne0, hne1]
      · rw [multiLeafRay_sum_basis t α hl (fun i ↦ (B j i : ℚ))]
        by_cases hj : ∃ r : Fin k, j = Fin.castAdd k (t r) ∨ j = Fin.natAdd n r
        · obtain ⟨r, hr⟩ := hj
          have hjl : j ≠ l := fun h ↦ hl ⟨r, h ▸ hr⟩
          have hne0 : l ≠ Fin.castAdd k (t r) := fun h ↦ hl ⟨r, Or.inl h⟩
          have hne1 : l ≠ Fin.natAdd n r := fun h ↦ hl ⟨r, Or.inr h⟩
          have hex : ∃ s : Fin k, j = Fin.castAdd k (t s) ∨ j = Fin.natAdd n s := ⟨r, hr⟩
          have hch : Classical.choose hex = r := choose_block_idx ht_inj hex hr
          rw [ite_eq_right_iff.mpr (fun h ↦ (hjl h).elim)]
          simp only [B, Matrix.of_apply, hex, ↓reduceDIte, hch]
          cases finToBits α r <;> rcases hr with rfl | rfl <;> simp [hne0, hne1]
        · simp only [B, Matrix.of_apply, hj, ↓reduceDIte]
          by_cases h : l = j <;> simp [h, Ne.symm]
  support_eq_orthant w hw := by
    classical
    let b : Fin k → Bool := fun r ↦ decide (w (Fin.natAdd n r) < w (Fin.castAdd k (t r)))
    let α : Fin (2 ^ k) := bitsToFin b
    let c : Fin (n + k) → ℚ := fun j ↦
      if h : ∃ r : Fin k, j = Fin.castAdd k (t r) ∨ j = Fin.natAdd n r then
        let r := Classical.choose h
        if finToBits α r then
          if j = Fin.natAdd n r then 2 * w (Fin.natAdd n r)
          else w (Fin.castAdd k (t r)) - w (Fin.natAdd n r)
        else
          if j = Fin.castAdd k (t r) then 2 * w (Fin.castAdd k (t r))
          else w (Fin.natAdd n r) - w (Fin.castAdd k (t r))
      else w j
    refine ⟨α, c, fun j ↦ ?_, fun i ↦ ?_⟩
    · by_cases hj : ∃ r : Fin k, j = Fin.castAdd k (t r) ∨ j = Fin.natAdd n r
      · obtain ⟨r, hr⟩ := hj
        have hex : ∃ s : Fin k, j = Fin.castAdd k (t s) ∨ j = Fin.natAdd n s := ⟨r, hr⟩
        have hch : Classical.choose hex = r := choose_block_idx ht_inj hex hr
        have hbit : finToBits α r = decide (w (Fin.natAdd n r) < w (Fin.castAdd k (t r))) :=
          finToBits_bitsToFin b r
        simp only [c, hex, ↓reduceDIte, hch, hbit]
        split_ifs with hlt <;> simp only [decide_eq_true_eq, not_lt] at hlt
        · exact mul_nonneg (by norm_num) (hw _)
        · linarith
        · exact mul_nonneg (by norm_num) (hw _)
        · linarith
      · simp only [c, hj, ↓reduceDIte]; exact hw j
    · by_cases hi : ∃ r : Fin k, i = Fin.castAdd k (t r) ∨ i = Fin.natAdd n r
      · obtain ⟨r, hr⟩ := hi
        have hne := castAdd_t_ne_natAdd t r r
        have hsupp : ∀ j : Fin (n + k), j ≠ Fin.castAdd k (t r) → j ≠ Fin.natAdd n r →
            c j * multiLeafRay t α j i = 0 := fun j hj0 hj1 ↦ by
          by_cases hj : ∃ r' : Fin k, j = Fin.castAdd k (t r') ∨ j = Fin.natAdd n r'
          · obtain ⟨r', hr'⟩ := hj
            have hrr' : r ≠ r' := fun h ↦ by
              subst h; rcases hr' with h | h <;> [exact hj0 h; exact hj1 h]
            have hi0 : i ≠ Fin.castAdd k (t r') := fun h ↦ by
              rcases hr with rfl | rfl
              · exact hrr' (ht_inj (Fin.castAdd_injective n k h))
              · exact (castAdd_t_ne_natAdd t r' r).symm h
            have hi1 : i ≠ Fin.natAdd n r' := fun h ↦ by
              rcases hr with rfl | rfl
              · exact castAdd_t_ne_natAdd t r r' h
              · exact hrr' (natAdd_injective h)
            rw [multiLeafRay_of_mem_eq_zero ht_inj α hr' hi0 hi1, mul_zero]
          · rw [multiLeafRay_of_notMem t α hj]
            have hij : i ≠ j := fun h ↦ hj ⟨r, h ▸ hr⟩
            simp [basisRay, hij]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.castAdd k (t r))),
          ← Finset.add_sum_erase (Finset.univ.erase _) _
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase (Fin.castAdd k (t r))).erase (Fin.natAdd n r),
            c j * multiLeafRay t α j i = 0 :=
          Finset.sum_eq_zero fun j hj ↦
            hsupp j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              (Finset.mem_erase.mp hj).1
        rw [hrest, add_zero]
        have hc0 : c (Fin.castAdd k (t r)) =
            if finToBits α r then w (Fin.castAdd k (t r)) - w (Fin.natAdd n r)
            else 2 * w (Fin.castAdd k (t r)) := by
          have hex : ∃ r' : Fin k,
              Fin.castAdd k (t r) = Fin.castAdd k (t r') ∨
              Fin.castAdd k (t r) = Fin.natAdd n r' := ⟨r, Or.inl rfl⟩
          have hch := choose_block_idx ht_inj hex (Or.inl rfl)
          simp only [c, hex, ↓reduceDIte, hch, hne, ↓reduceIte]
        have hc1 : c (Fin.natAdd n r) =
            if finToBits α r then 2 * w (Fin.natAdd n r)
            else w (Fin.natAdd n r) - w (Fin.castAdd k (t r)) := by
          have hex : ∃ r' : Fin k,
              Fin.natAdd n r = Fin.castAdd k (t r') ∨
              Fin.natAdd n r = Fin.natAdd n r' := ⟨r, Or.inr rfl⟩
          have hch := choose_block_idx ht_inj hex (Or.inr rfl)
          simp only [c, hex, ↓reduceDIte, hch, hne.symm, ↓reduceIte]
        rw [hc0, hc1, multiLeafRay_of_mem ht_inj α (Or.inl rfl),
          multiLeafRay_of_mem ht_inj α (Or.inr rfl)]
        cases finToBits α r <;> rcases hr with rfl | rfl <;>
          simp [pairRay, halfRay, basisRay, hne, hne.symm] <;> ring
      · rw [Finset.sum_eq_single i]
        · have hc : c i = w i := by simp only [c, hi, ↓reduceDIte]
          rw [hc, multiLeafRay_of_notMem t α hi]; simp [basisRay]
        · intro j _ hji
          by_cases hj : ∃ r : Fin k, j = Fin.castAdd k (t r) ∨ j = Fin.natAdd n r
          · obtain ⟨r, hr⟩ := hj
            have hne0 : i ≠ Fin.castAdd k (t r) := fun h ↦ hi ⟨r, Or.inl h⟩
            have hne1 : i ≠ Fin.natAdd n r := fun h ↦ hi ⟨r, Or.inr h⟩
            rw [multiLeafRay_of_mem_eq_zero ht_inj α hr hne0 hne1, mul_zero]
          · rw [multiLeafRay_of_notMem t α hj]; simp [basisRay, hji.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
  supportFun α i := multiLeafSupportFun t α i
  supportFun_le α β j := by
    by_cases hj : ∃ r : Fin k, j = Fin.castAdd k (t r) ∨ j = Fin.natAdd n r
    · obtain ⟨r, hr⟩ := hj
      rw [multiLeafRay_sum_pair ht_inj α hr, multiLeafRay_sum_pair ht_inj α hr,
        multiLeafSupportFun_of_mem ht_inj α (Or.inl rfl),
        multiLeafSupportFun_of_mem ht_inj α (Or.inr rfl),
        multiLeafSupportFun_of_mem ht_inj β (Or.inl rfl),
        multiLeafSupportFun_of_mem ht_inj β (Or.inr rfl),
        multiLeafRay_of_mem ht_inj α hr]
      have hne := castAdd_t_ne_natAdd t r r
      cases finToBits α r <;> cases finToBits β r <;> rcases hr with rfl | rfl <;>
        simp [pairRay, halfRay, basisRay, hne, hne.symm]
    · rw [multiLeafRay_sum_basis t α hj, multiLeafRay_sum_basis t α hj,
        multiLeafSupportFun_of_notMem t α hj, multiLeafSupportFun_of_notMem t β hj]
  supportFun_eq_iff α β j := by
    by_cases hj : ∃ r : Fin k, j = Fin.castAdd k (t r) ∨ j = Fin.natAdd n r
    · obtain ⟨r, hr⟩ := hj
      have hne := castAdd_t_ne_natAdd t r r
      rw [multiLeafRay_sum_pair ht_inj α hr, multiLeafRay_sum_pair ht_inj α hr,
        multiLeafSupportFun_of_mem ht_inj α (Or.inl rfl),
        multiLeafSupportFun_of_mem ht_inj α (Or.inr rfl),
        multiLeafSupportFun_of_mem ht_inj β (Or.inl rfl),
        multiLeafSupportFun_of_mem ht_inj β (Or.inr rfl),
        multiLeafRay_of_mem ht_inj α hr]
      have hhalf_eq : ∃ l : Fin (n + k),
          multiLeafRay t β l = halfRay (Fin.castAdd k (t r)) (Fin.natAdd n r) := by
        cases hβ : finToBits β r
        · refine ⟨Fin.castAdd k (t r), ?_⟩
          rw [multiLeafRay_of_mem ht_inj β (Or.inl rfl)]; simp [hβ, pairRay]
        · refine ⟨Fin.natAdd n r, ?_⟩
          rw [multiLeafRay_of_mem ht_inj β (Or.inr rfl)]; simp [hβ, pairRay, halfRay_comm]
      have hbasis_ne : ∀ b : Fin (n + k),
          (b = Fin.castAdd k (t r) ∧ finToBits β r = false) ∨
          (b = Fin.natAdd n r ∧ finToBits β r = true) →
          ¬ ∃ l : Fin (n + k), multiLeafRay t β l = basisRay b := by
        rintro b hb ⟨l, hl⟩
        have hb_mem : b = Fin.castAdd k (t r) ∨ b = Fin.natAdd n r := by
          rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
        have h1 := congrFun hl b
        by_cases hl_mem : ∃ r' : Fin k, l = Fin.castAdd k (t r') ∨ l = Fin.natAdd n r'
        · obtain ⟨r', hr'⟩ := hl_mem
          by_cases hrr' : r' = r
          · rcases hrr' with rfl
            rw [multiLeafRay_of_mem ht_inj β hr'] at h1
            have hne' := castAdd_t_ne_natAdd t r' r'
            have := hne'.symm
            rcases hb with ⟨rfl, hβ'⟩ | ⟨rfl, hβ'⟩ <;> rcases hr' with rfl | rfl <;>
              (dsimp only [pairRay] at h1; split_ifs at h1 <;>
                dsimp only [halfRay, basisRay] at h1 <;> split_ifs at h1 <;> simp_all)
          · have hne00 : Fin.castAdd k (t r) ≠ Fin.castAdd k (t r') := fun h ↦
              hrr' (ht_inj (Fin.castAdd_injective n k h)).symm
            have hne11 : Fin.natAdd n r ≠ Fin.natAdd n r' := fun h ↦ hrr' (natAdd_injective h).symm
            have hb0 : b ≠ Fin.castAdd k (t r') := by
              rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩
              exacts [hne00, (castAdd_t_ne_natAdd t r' r).symm]
            have hb1 : b ≠ Fin.natAdd n r' := by
              rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩
              exacts [castAdd_t_ne_natAdd t r r', hne11]
            rw [multiLeafRay_of_mem_eq_zero ht_inj β hr' hb0 hb1] at h1; norm_num [basisRay] at h1
        · rw [multiLeafRay_of_notMem t β hl_mem] at h1
          have hlb : l = b := by
            have h2 : basisRay l b = 1 := by simpa [basisRay] using h1
            dsimp only [basisRay] at h2; split_ifs at h2 with h <;> simp_all
          exact hl_mem ⟨r, hlb ▸ hb_mem⟩
      cases hα : finToBits α r <;> cases hβ : finToBits β r <;> rcases hr with rfl | rfl
      · conv_lhs => simp [hα, hβ, pairRay, halfRay, basisRay, hne, hne.symm]
        conv_rhs => simp [hα, pairRay, hne]
        exact ⟨fun _ ↦ hhalf_eq, fun _ ↦ trivial⟩
      · conv_lhs => simp [hα, hβ, pairRay, halfRay, basisRay, hne, hne.symm]
        conv_rhs => simp [hα, pairRay, hne.symm]
        exact ⟨fun _ ↦ ⟨Fin.natAdd n r, by
          rw [multiLeafRay_of_mem ht_inj β (Or.inr rfl)]; simp [hβ, pairRay, hne.symm]⟩,
          fun _ ↦ trivial⟩
      · conv_lhs => simp [hα, hβ, pairRay, halfRay, basisRay, hne, hne.symm]
        conv_rhs => simp [hα, pairRay, hne]
        exact ⟨fun _ ↦ hhalf_eq, fun _ ↦ trivial⟩
      · conv_lhs => simp [hα, hβ, pairRay, halfRay, basisRay, hne, hne.symm]
        conv_rhs => simp [hα, pairRay, hne.symm]
        exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h (hbasis_ne _ (Or.inr ⟨rfl, hβ⟩))⟩
      · conv_lhs => simp [hα, hβ, pairRay, halfRay, basisRay, hne, hne.symm]
        conv_rhs => simp [hα, pairRay, hne]
        exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h (hbasis_ne _ (Or.inl ⟨rfl, hβ⟩))⟩
      · conv_lhs => simp [hα, hβ, pairRay, halfRay, basisRay, hne, hne.symm]
        conv_rhs => simp [hα, pairRay, hne.symm]
        exact ⟨fun _ ↦ by simpa [halfRay_comm] using hhalf_eq, fun _ ↦ trivial⟩
      · conv_lhs => simp [hα, hβ, pairRay, halfRay, basisRay, hne, hne.symm]
        conv_rhs => simp [hα, pairRay, hne]
        exact ⟨fun _ ↦ ⟨Fin.castAdd k (t r), by
          rw [multiLeafRay_of_mem ht_inj β (Or.inl rfl)]; simp [hβ, pairRay, hne]⟩,
          fun _ ↦ trivial⟩
      · conv_lhs => simp [hα, hβ, pairRay, halfRay, basisRay, hne, hne.symm]
        conv_rhs => simp [hα, pairRay, hne.symm]
        exact ⟨fun _ ↦ by simpa [halfRay_comm] using hhalf_eq, fun _ ↦ trivial⟩
    · rw [multiLeafRay_sum_basis t α hj, multiLeafRay_sum_basis t α hj,
        multiLeafSupportFun_of_notMem t α hj, multiLeafSupportFun_of_notMem t β hj]
      refine ⟨fun _ ↦ ⟨j, by rw [multiLeafRay_of_notMem t β hj, multiLeafRay_of_notMem t α hj]⟩,
        fun _ ↦ rfl⟩

@[simp] theorem multiLeafQuadFan_numCharts {n k : ℕ} (t : Fin k → Fin n)
    (ht_inj : Function.Injective t) :
    (multiLeafQuadFan t ht_inj).numCharts = 2 ^ k := by
  unfold multiLeafQuadFan; rfl

/-- `NeZero` instance enabling `0` numeral on `Fin (multiLeafQuadFan t ht_inj).numCharts`. -/
instance instNeZeroMultiLeafNumCharts {n k : ℕ} (t : Fin k → Fin n)
    (ht_inj : Function.Injective t) :
    NeZero (multiLeafQuadFan t ht_inj).numCharts :=
  ⟨by rw [multiLeafQuadFan_numCharts]; exact pow_ne_zero k (by decide)⟩

private lemma multiLeafQuadFan_chartPullback_X_other {n k : ℕ} {t : Fin k → Fin n}
    (ht_inj : Function.Injective t) (α : Fin (multiLeafQuadFan t ht_inj).numCharts)
    {j : Fin n} (hj : ∀ r : Fin k, t r ≠ j) :
    (multiLeafQuadFan t ht_inj).chartPullback α (X (Fin.castAdd k j)) = X (Fin.castAdd k j) := by
  have hn : ¬ ∃ r : Fin k,
      Fin.castAdd k j = Fin.castAdd k (t r) ∨ Fin.castAdd k j = Fin.natAdd n r := by
    rintro ⟨r, h | h⟩
    · exact hj r (Fin.castAdd_injective n k h).symm
    · have hv := congrArg Fin.val h; rw [Fin.val_castAdd, Fin.val_natAdd] at hv
      have := j.isLt; omega
  have hinv : (fun i ↦ ((Finsupp.single (Fin.castAdd k j) (1 : ℕ) : Fin (n + k) →₀ ℕ) i : ℤ)) ∈
      invMonomialLattice (multiLeafQuadSignAction t) := by
    rw [mem_invMonomialLattice_multiLeafQuadSignAction_iff]; intro r
    have h1 : Fin.castAdd k (t r) ≠ Fin.castAdd k j := fun h ↦ hj r (Fin.castAdd_injective n k h)
    have h2 : Fin.natAdd n r ≠ Fin.castAdd k j := (castAdd_ne_natAdd j r).symm
    simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
  obtain ⟨e, he, hpb⟩ := (multiLeafQuadFan t ht_inj).chartPullback_monomial α hinv
    (fun _ ↦ Int.natCast_nonneg _) 1
  have hmon : monomial (Finsupp.equivFunOnFinite.symm fun i ↦
      ((Finsupp.single (Fin.castAdd k j) (1 : ℕ) : Fin (n + k) →₀ ℕ) i : ℤ).toNat)
      (1 : ℂ) = X (Fin.castAdd k j) := by
    rw [← pow_one (X (Fin.castAdd k j) : MvPolynomial (Fin (n + k)) ℂ), X_pow_eq_monomial]
    congr 1; ext i; simp
  rw [hmon] at hpb; rw [hpb]
  have he_eq : e = Finsupp.single (Fin.castAdd k j) 1 := by
    funext l
    have hl := he l
    have hsum : ∑ i : Fin (n + k),
        (((Finsupp.single (Fin.castAdd k j) (1 : ℕ) : Fin (n + k) →₀ ℕ) i : ℤ) : ℚ) *
        (multiLeafQuadFan t ht_inj).ray α l i =
        (multiLeafQuadFan t ht_inj).ray α l (Fin.castAdd k j) := by
      rw [Finset.sum_eq_single (Fin.castAdd k j)]
      · simp
      · intro i _ hi; simp [Finsupp.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hl; clear hsum
    change multiLeafRay t α l (Fin.castAdd k j) = (e l : ℚ) at hl
    by_cases hlj : l = Fin.castAdd k j
    · subst hlj; rw [multiLeafRay_of_notMem t α hn] at hl
      simp only [basisRay, ↓reduceIte] at hl
      simp only [Finsupp.single_eq_same]; exact_mod_cast hl.symm
    · have hval : multiLeafRay t α l (Fin.castAdd k j) = 0 := by
        by_cases hl_mem : ∃ r : Fin k, l = Fin.castAdd k (t r) ∨ l = Fin.natAdd n r
        · obtain ⟨r, hr⟩ := hl_mem
          have h1 : Fin.castAdd k j ≠ Fin.castAdd k (t r) := fun h ↦
            hj r (Fin.castAdd_injective n k h).symm
          have h2 : Fin.castAdd k j ≠ Fin.natAdd n r := fun h ↦ by
            have hv := congrArg Fin.val h; rw [Fin.val_castAdd, Fin.val_natAdd] at hv
            have := j.isLt; omega
          exact multiLeafRay_of_mem_eq_zero ht_inj α hr h1 h2
        · rw [multiLeafRay_of_notMem t α hl_mem]
          dsimp only [basisRay]; simp only [Ne.symm hlj, ↓reduceIte]
      rw [hval] at hl; simp only [Finsupp.single_eq_of_ne hlj]; exact_mod_cast hl.symm
  have hsym : Finsupp.equivFunOnFinite.symm e = Finsupp.single (Fin.castAdd k j) 1 := by
    ext l; simp [he_eq]
  rw [hsym, ← pow_one (X (Fin.castAdd k j) : MvPolynomial (Fin (n + k)) ℂ), X_pow_eq_monomial]

private lemma multiLeafQuadFan_chartPullback_X_pow_two_mul_left {n k : ℕ} {t : Fin k → Fin n}
    (ht_inj : Function.Injective t) (α : Fin (multiLeafQuadFan t ht_inj).numCharts)
    (r : Fin k) (m : ℕ) :
    (multiLeafQuadFan t ht_inj).chartPullback α (X (Fin.castAdd k (t r)) ^ (2 * m)) =
      if finToBits α r
      then X (Fin.castAdd k (t r)) ^ (2 * m) * X (Fin.natAdd n r) ^ m
      else X (Fin.castAdd k (t r)) ^ m := by
  have hinv : (fun i ↦ ((Finsupp.single (Fin.castAdd k (t r)) (2 * m) : Fin (n + k) →₀ ℕ) i :
      ℤ)) ∈ invMonomialLattice (multiLeafQuadSignAction t) := by
    rw [mem_invMonomialLattice_multiLeafQuadSignAction_iff]; intro r'
    by_cases hrr' : r' = r
    · subst r'; have hne := castAdd_t_ne_natAdd t r r
      simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm]
    · have h1 : Fin.castAdd k (t r') ≠ Fin.castAdd k (t r) := fun h ↦
        hrr' (ht_inj (Fin.castAdd_injective n k h))
      have h2 := (castAdd_t_ne_natAdd t r r').symm
      simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
  obtain ⟨e, he, hpb⟩ := (multiLeafQuadFan t ht_inj).chartPullback_monomial α hinv
    (fun _ ↦ Int.natCast_nonneg _) 1
  have hmon : monomial (Finsupp.equivFunOnFinite.symm fun i ↦
      ((Finsupp.single (Fin.castAdd k (t r)) (2 * m) : Fin (n + k) →₀ ℕ) i : ℤ).toNat)
      (1 : ℂ) = X (Fin.castAdd k (t r)) ^ (2 * m) := by
    rw [X_pow_eq_monomial]; congr 1; ext i; simp
  rw [hmon] at hpb; rw [hpb]
  have he_eq : e = if finToBits α r
      then Finsupp.single (Fin.castAdd k (t r)) (2 * m) + Finsupp.single (Fin.natAdd n r) m
      else Finsupp.single (Fin.castAdd k (t r)) m := by
    funext l
    have hl := he l
    have hsum : ∑ i : Fin (n + k),
        (((Finsupp.single (Fin.castAdd k (t r)) (2 * m) : Fin (n + k) →₀ ℕ) i : ℤ) : ℚ) *
        (multiLeafQuadFan t ht_inj).ray α l i =
        2 * (m : ℚ) * (multiLeafQuadFan t ht_inj).ray α l (Fin.castAdd k (t r)) := by
      rw [Finset.sum_eq_single (Fin.castAdd k (t r))]
      · simp
      · intro i _ hi; simp [Finsupp.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hl; clear hsum
    change 2 * (m : ℚ) * multiLeafRay t α l (Fin.castAdd k (t r)) = (e l : ℚ) at hl
    have hne := castAdd_t_ne_natAdd t r r
    by_cases hl_mem : ∃ r' : Fin k, l = Fin.castAdd k (t r') ∨ l = Fin.natAdd n r'
    · obtain ⟨r', hr'⟩ := hl_mem
      by_cases hrr' : r' = r
      · subst r'
        rw [multiLeafRay_of_mem ht_inj α hr'] at hl
        cases hbit : finToBits (α : Fin (2 ^ k)) r <;> rcases hr' with rfl | rfl <;> rw [hbit] at hl
        · simp only [Bool.false_eq_true, ↓reduceIte, pairRay, halfRay, true_or,
            Finsupp.single_eq_same] at hl ⊢
          exact_mod_cast (by linarith : (e (Fin.castAdd k (t r)) : ℚ) = (m : ℚ))
        · simp only [Bool.false_eq_true, ↓reduceIte, pairRay, basisRay, hne, hne.symm, mul_zero,
            Finsupp.single_eq_of_ne hne.symm] at hl ⊢
          exact_mod_cast hl.symm
        · simp only [↓reduceIte, pairRay, basisRay, hne, mul_one, Finsupp.add_apply,
            Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero] at hl ⊢
          exact_mod_cast (by push_cast; linarith :
            (e (Fin.castAdd k (t r)) : ℚ) = ((2 * m : ℕ) : ℚ))
        · simp only [↓reduceIte, pairRay, halfRay, or_true, Finsupp.add_apply,
            Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_same, zero_add] at hl ⊢
          exact_mod_cast (by linarith : (e (Fin.natAdd n r) : ℚ) = (m : ℚ))
      · have h1 : Fin.castAdd k (t r) ≠ Fin.castAdd k (t r') := fun h ↦
          hrr' (ht_inj (Fin.castAdd_injective n k h)).symm
        have hnat : Fin.natAdd n r ≠ Fin.natAdd n r' := fun h ↦ hrr' (natAdd_injective h).symm
        have h2 := castAdd_t_ne_natAdd t r r'
        have h3 := (castAdd_t_ne_natAdd t r' r).symm
        rw [multiLeafRay_of_mem_eq_zero ht_inj α hr' h1 h2, mul_zero] at hl
        have he0 : e l = 0 := by exact_mod_cast hl.symm
        rw [he0]; cases finToBits α r <;> rcases hr' with rfl | rfl <;>
          simp [h1.symm, h2.symm, h3, hnat.symm]
    · rw [multiLeafRay_of_notMem t α hl_mem] at hl
      have hne0 : Fin.castAdd k (t r) ≠ l := fun h ↦ hl_mem ⟨r, Or.inl h.symm⟩
      have hne1 : Fin.natAdd n r ≠ l := fun h ↦ hl_mem ⟨r, Or.inr h.symm⟩
      simp [basisRay, hne0] at hl
      have he0 : e l = 0 := by exact_mod_cast hl.symm
      rw [he0]; cases finToBits α r <;> simp [hne0.symm, hne1.symm]
  have hsym : Finsupp.equivFunOnFinite.symm e =
      if finToBits α r
      then Finsupp.single (Fin.castAdd k (t r)) (2 * m) + Finsupp.single (Fin.natAdd n r) m
      else Finsupp.single (Fin.castAdd k (t r)) m := by
    ext l; simp [he_eq]
  rw [hsym]; split_ifs
  · rw [← one_mul (1 : ℂ), ← monomial_mul_monomial, ← X_pow_eq_monomial, ← X_pow_eq_monomial]
  · rw [← X_pow_eq_monomial]

private lemma multiLeafQuadFan_chartPullback_X_sq_right {n k : ℕ} {t : Fin k → Fin n}
    (ht_inj : Function.Injective t) (α : Fin (multiLeafQuadFan t ht_inj).numCharts)
    (r : Fin k) :
    (multiLeafQuadFan t ht_inj).chartPullback α (X (Fin.natAdd n r) ^ 2) =
      if finToBits α r then X (Fin.natAdd n r)
      else X (Fin.natAdd n r) ^ 2 * X (Fin.castAdd k (t r)) := by
  have hinv : (fun i ↦ ((Finsupp.single (Fin.natAdd n r) (2 : ℕ) : Fin (n + k) →₀ ℕ) i : ℤ)) ∈
      invMonomialLattice (multiLeafQuadSignAction t) := by
    rw [mem_invMonomialLattice_multiLeafQuadSignAction_iff]; intro r'
    by_cases hrr' : r' = r
    · subst r'; have hne := castAdd_t_ne_natAdd t r r
      simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne]
    · have h1 := castAdd_t_ne_natAdd t r' r
      have h2 : Fin.natAdd n r' ≠ Fin.natAdd n r := fun h ↦ hrr' (natAdd_injective h)
      simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
  obtain ⟨e, he, hpb⟩ := (multiLeafQuadFan t ht_inj).chartPullback_monomial α hinv
    (fun _ ↦ Int.natCast_nonneg _) 1
  have hmon : monomial (Finsupp.equivFunOnFinite.symm fun i ↦
      ((Finsupp.single (Fin.natAdd n r) (2 : ℕ) : Fin (n + k) →₀ ℕ) i : ℤ).toNat)
      (1 : ℂ) = X (Fin.natAdd n r) ^ 2 := by
    rw [X_pow_eq_monomial]; congr 1; ext i; simp
  rw [hmon] at hpb; rw [hpb]
  have he_eq : e = if finToBits α r
      then Finsupp.single (Fin.natAdd n r) 1
      else Finsupp.single (Fin.natAdd n r) 2 + Finsupp.single (Fin.castAdd k (t r)) 1 := by
    funext l
    have hl := he l
    have hsum : ∑ i : Fin (n + k),
        (((Finsupp.single (Fin.natAdd n r) (2 : ℕ) : Fin (n + k) →₀ ℕ) i : ℤ) : ℚ) *
        (multiLeafQuadFan t ht_inj).ray α l i =
        2 * (multiLeafQuadFan t ht_inj).ray α l (Fin.natAdd n r) := by
      rw [Finset.sum_eq_single (Fin.natAdd n r)]
      · simp
      · intro i _ hi; simp [Finsupp.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hl; clear hsum
    change 2 * multiLeafRay t α l (Fin.natAdd n r) = (e l : ℚ) at hl
    have hne := castAdd_t_ne_natAdd t r r
    by_cases hl_mem : ∃ r' : Fin k, l = Fin.castAdd k (t r') ∨ l = Fin.natAdd n r'
    · obtain ⟨r', hr'⟩ := hl_mem
      by_cases hrr' : r' = r
      · subst r'
        rw [multiLeafRay_of_mem ht_inj α hr'] at hl
        cases hbit : finToBits (α : Fin (2 ^ k)) r <;> rcases hr' with rfl | rfl <;> rw [hbit] at hl
        · simp only [Bool.false_eq_true, ↓reduceIte, pairRay, halfRay, or_true, Finsupp.add_apply,
            Finsupp.single_eq_of_ne hne, Finsupp.single_eq_same, zero_add] at hl ⊢
          exact_mod_cast (by linarith : (e (Fin.castAdd k (t r)) : ℚ) = (1 : ℚ))
        · simp only [Bool.false_eq_true, ↓reduceIte, pairRay, basisRay, hne.symm, Finsupp.add_apply,
            Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, add_zero] at hl ⊢
          exact_mod_cast (by linarith : (e (Fin.natAdd n r) : ℚ) = (2 : ℚ))
        · simp only [↓reduceIte, pairRay, basisRay, hne, hne.symm, mul_zero,
            Finsupp.single_eq_of_ne hne] at hl ⊢
          exact_mod_cast hl.symm
        · simp only [↓reduceIte, pairRay, halfRay, true_or, Finsupp.single_eq_same] at hl ⊢
          exact_mod_cast (by linarith : (e (Fin.natAdd n r) : ℚ) = (1 : ℚ))
      · have h1 := (castAdd_t_ne_natAdd t r' r).symm
        have h2 : Fin.natAdd n r ≠ Fin.natAdd n r' := fun h ↦ hrr' (natAdd_injective h).symm
        have h3 := (castAdd_t_ne_natAdd t r r').symm
        have h4 : Fin.castAdd k (t r) ≠ Fin.castAdd k (t r') := fun h ↦
          hrr' (ht_inj (Fin.castAdd_injective n k h)).symm
        rw [multiLeafRay_of_mem_eq_zero ht_inj α hr' h1 h2, mul_zero] at hl
        have he0 : e l = 0 := by exact_mod_cast hl.symm
        rw [he0]; cases finToBits α r <;> rcases hr' with rfl | rfl <;>
          simp [h1.symm, h2.symm, h3, h4.symm]
    · rw [multiLeafRay_of_notMem t α hl_mem] at hl
      have hne0 : Fin.castAdd k (t r) ≠ l := fun h ↦ hl_mem ⟨r, Or.inl h.symm⟩
      have hne1 : Fin.natAdd n r ≠ l := fun h ↦ hl_mem ⟨r, Or.inr h.symm⟩
      simp [basisRay, hne1] at hl
      have he0 : e l = 0 := by exact_mod_cast hl.symm
      rw [he0]; cases finToBits α r <;> simp [hne0.symm, hne1.symm]
  have hsym : Finsupp.equivFunOnFinite.symm e =
      if finToBits α r
      then Finsupp.single (Fin.natAdd n r) 1
      else Finsupp.single (Fin.natAdd n r) 2 + Finsupp.single (Fin.castAdd k (t r)) 1 := by
    ext l; simp [he_eq]
  rw [hsym]; split_ifs
  · rw [← X_pow_eq_monomial, pow_one]
  · rw [← one_mul (1 : ℂ), ← monomial_mul_monomial, ← X_pow_eq_monomial, ← X_pow_eq_monomial,
      pow_one]

/-- Invariance of `rename (Fin.castAdd k) f₀ + ∑ r, X (Fin.natAdd n r) ^ 2` under
`multiLeafQuadSignAction t` when `f₀` has even exponents at every `t r`. -/
theorem rescale_multiLeafQuadSignAction_rename_add_sum_sq {n k : ℕ} (t : Fin k → Fin n)
    {f₀ : MvPolynomial (Fin n) ℂ} (heven : ∀ r : Fin k, ∀ d ∈ f₀.support, Even (d (t r)))
    (g : Fin k → Multiplicative (ZMod 2)) :
    rescale (fun i ↦ (multiLeafQuadSignAction t g i : ℂ))
        (rename (Fin.castAdd k) f₀ + ∑ r : Fin k, X (Fin.natAdd n r) ^ 2) =
      rename (Fin.castAdd k) f₀ + ∑ r : Fin k, X (Fin.natAdd n r) ^ 2 := by
  have hinv_f₀ : ∀ r : Fin k, ∀ u : Multiplicative (ZMod 2),
      rescale (fun i ↦ (a1SignAction (Fin.castAdd k (t r)) (Fin.natAdd n r) u i : ℂ))
        (rename (Fin.castAdd k) f₀) = rename (Fin.castAdd k) f₀ := by
    intro r u
    revert u; rw [forall_rescale_a1SignAction_eq_iff]
    have hcomp : rescale (fun i : Fin (n + k) ↦
          if i = Fin.castAdd k (t r) ∨ i = Fin.natAdd n r then (-1 : ℂ) else 1)
          (rename (Fin.castAdd k) f₀) =
        rename (Fin.castAdd k) (rescale (Function.update (1 : Fin n → ℂ) (t r) (-1)) f₀) := by
      rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun j ↦ ?_) f₀
      simp only [AlgHom.comp_apply, rename_X, rescale_X, map_mul, rename_C]
      by_cases hjt : j = t r
      · subst hjt; simp [Function.update_self]
      · have h1 : Fin.castAdd k j ≠ Fin.castAdd k (t r) := fun h ↦
          hjt (Fin.castAdd_injective n k h)
        simp [Function.update_of_ne hjt, h1, castAdd_ne_natAdd j r]
    rw [hcomp, (forall_even_support_iff_rescale_neg_one (t r) f₀).mp (heven r)]
  rw [map_add, map_sum]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun r _ ↦ ?_)
  · ext d; rw [coeff_rescale]
    by_cases hd : d ∈ (rename (Fin.castAdd k) f₀).support
    · have hprod1 : (d.prod fun i m ↦ (multiLeafQuadSignAction t g i : ℂ) ^ m) = 1 := by
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        calc ∏ i : Fin (n + k), (multiLeafQuadSignAction t g i : ℂ) ^ d i
            = ∏ i : Fin (n + k), ∏ r : Fin k,
                (a1SignAction (Fin.castAdd k (t r)) (Fin.natAdd n r) (g r) i : ℂ) ^ d i :=
              Finset.prod_congr rfl fun i _ ↦ by
                simp only [multiLeafQuadSignAction, MonoidHom.coe_mk, OneHom.coe_mk,
                  Units.coe_prod, Finset.prod_pow]
          _ = ∏ r : Fin k, ∏ i : Fin (n + k),
                (a1SignAction (Fin.castAdd k (t r)) (Fin.natAdd n r) (g r) i : ℂ) ^ d i :=
              Finset.prod_comm
          _ = 1 := Finset.prod_eq_one fun r _ ↦ by
              have hc := congrArg (fun p : MvPolynomial (Fin (n + k)) ℂ ↦ p.coeff d)
                (hinv_f₀ r (g r))
              rw [coeff_rescale, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)] at hc
              exact mul_right_cancel₀ (mem_support_iff.mp hd) (hc.trans (one_mul _).symm)
      rw [hprod1, one_mul]
    · rw [notMem_support_iff.mp hd, mul_zero]
  · rw [map_pow, rescale_X, mul_pow, ← map_pow]
    have hsq : (multiLeafQuadSignAction t g (Fin.natAdd n r) : ℂ) ^ 2 = 1 := by
      rw [multiLeafQuadSignAction_apply_natAdd]; split_ifs <;> norm_num
    rw [hsq, map_one, one_mul]

private noncomputable def multiLeafPhi {n k : ℕ} (t : Fin k → Fin n) (α : Fin (2 ^ k)) :
    Fin n → MvPolynomial (Fin (n + k)) ℂ := by
  classical
  exact fun j ↦
    if h : ∃ r : Fin k, t r = j then
      if finToBits α (Classical.choose h)
      then X (Fin.castAdd k j) ^ 2 * X (Fin.natAdd n (Classical.choose h))
      else X (Fin.castAdd k j)
    else X (Fin.castAdd k j)

private lemma multiLeafPhi_apply_t {n k : ℕ} {t : Fin k → Fin n} (ht_inj : Function.Injective t)
    (α : Fin (2 ^ k)) (r : Fin k) :
    multiLeafPhi t α (t r) =
      if finToBits α r then X (Fin.castAdd k (t r)) ^ 2 * X (Fin.natAdd n r)
      else X (Fin.castAdd k (t r)) := by
  classical
  have hex : ∃ r' : Fin k, t r' = t r := ⟨r, rfl⟩
  have hch : Classical.choose hex = r := ht_inj (Classical.choose_spec hex)
  simp only [multiLeafPhi, hex, ↓reduceDIte, hch]

private lemma multiLeafPhi_apply_other {n k : ℕ} (t : Fin k → Fin n) (α : Fin (2 ^ k))
    {j : Fin n} (hj : ∀ r : Fin k, t r ≠ j) :
    multiLeafPhi t α j = X (Fin.castAdd k j) := by
  classical
  have hn : ¬ ∃ r : Fin k, t r = j := fun ⟨r, hr⟩ ↦ hj r hr
  simp only [multiLeafPhi, hn, ↓reduceDIte]

private lemma chartPullback_multiLeafQuadFan_partial {n k : ℕ} {t : Fin k → Fin n}
    (ht_inj : Function.Injective t) (α : Fin (multiLeafQuadFan t ht_inj).numCharts)
    {f₀ : MvPolynomial (Fin n) ℂ} (heven : ∀ r : Fin k, ∀ d ∈ f₀.support, Even (d (t r))) :
    (multiLeafQuadFan t ht_inj).chartPullback α (rename (Fin.castAdd k) f₀) =
      aeval (multiLeafPhi t α) (multiHalveCoord t f₀) := by
  classical
  let α' : Fin (2 ^ k) := α
  let ψ : Fin n → MvPolynomial (Fin (n + k)) ℂ :=
    fun j ↦ if ∃ r : Fin k, t r = j then X (Fin.castAdd k j) ^ 2 else X (Fin.castAdd k j)
  have hren_f₀ : rename (Fin.castAdd k) f₀ = aeval ψ (multiHalveCoord t f₀) := by
    conv_lhs => rw [← multiHalveCoord_aeval_sq ht_inj heven, rename_eq_aeval, comp_aeval_apply]
    exact congrArg (fun φ ↦ aeval φ (multiHalveCoord t f₀)) (funext fun j ↦ by
      dsimp only [ψ]; split_ifs <;> simp)
  have hinv_ψ : ∀ j : Fin n, ∀ g : Fin k → Multiplicative (ZMod 2),
      rescale (fun i ↦ (multiLeafQuadSignAction t g i : ℂ)) (ψ j) = ψ j := fun j g ↦ by
    by_cases hj : ∃ r : Fin k, t r = j
    · obtain ⟨r, rfl⟩ := hj
      have hsq : ∀ g',
          (multiLeafQuadSignAction t g' (Fin.castAdd k (t r)) : ℂ) ^ 2 = 1 := fun g' ↦ by
        rw [multiLeafQuadSignAction, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_prod,
          ← Finset.prod_pow]
        exact Finset.prod_eq_one fun r' _ ↦ by rw [a1SignAction_apply]; split_ifs <;> norm_num
      have hex : ∃ r' : Fin k, t r' = t r := ⟨r, rfl⟩
      simp only [ψ, hex, ↓reduceIte]
      rw [map_pow, rescale_X, mul_pow, ← map_pow, hsq, map_one, one_mul]
    · simp only [ψ, hj, ↓reduceIte, rescale_X]
      have h1 : (multiLeafQuadSignAction t g (Fin.castAdd k j) : ℂ) = 1 := by
        simp only [multiLeafQuadSignAction, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_prod]
        exact Finset.prod_eq_one fun r _ ↦ by
          have h1' : Fin.castAdd k j ≠ Fin.castAdd k (t r) := fun h ↦
            hj ⟨r, (Fin.castAdd_injective n k h).symm⟩
          simp [a1SignAction_apply, h1', castAdd_ne_natAdd j r]
      rw [h1, map_one, one_mul]
  have hpb_ψ : ∀ j : Fin n,
      (multiLeafQuadFan t ht_inj).chartPullback α (ψ j) = multiLeafPhi t α' j := fun j ↦ by
    by_cases hj : ∃ r : Fin k, t r = j
    · obtain ⟨r, rfl⟩ := hj; have hex : ∃ r' : Fin k, t r' = t r := ⟨r, rfl⟩
      simp only [ψ, hex, ↓reduceIte, multiLeafPhi_apply_t ht_inj α' r]
      simpa using multiLeafQuadFan_chartPullback_X_pow_two_mul_left ht_inj α r 1
    · have hj' : ∀ r : Fin k, t r ≠ j := fun r hr ↦ hj ⟨r, hr⟩
      simp only [ψ, hj, ↓reduceIte, multiLeafPhi_apply_other t α' hj']
      exact multiLeafQuadFan_chartPullback_X_other ht_inj α hj'
  have hpb_prod : ∀ s : Finset (Fin n), ∀ d : Fin n →₀ ℕ,
      (multiLeafQuadFan t ht_inj).chartPullback α (∏ j ∈ s, ψ j ^ d j) =
        ∏ j ∈ s, multiLeafPhi t α' j ^ d j := fun s d ↦ by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.prod_empty, ← C_1, CrepantToricFan.chartPullback_C, C_1]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj,
        (multiLeafQuadFan t ht_inj).chartPullback_mul_of_invariant α
          (fun g ↦ by rw [map_pow, hinv_ψ j g])
          (fun g ↦ by
            rw [map_prod]
            exact Finset.prod_congr rfl fun l _ ↦ by rw [map_pow, hinv_ψ l g]),
        (multiLeafQuadFan t ht_inj).chartPullback_pow_of_invariant α (hinv_ψ j) (d j),
        hpb_ψ j, ih]
  rw [hren_f₀, (multiHalveCoord t f₀).as_sum, map_sum, chartPullback_sum_general, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [aeval_monomial, aeval_monomial, algebraMap_eq, ← smul_eq_C_mul, ← smul_eq_C_mul,
    (multiLeafQuadFan t ht_inj).chartPullback_smul,
    Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    hpb_prod Finset.univ d]

private lemma chartPullback_multiLeafQuadFan_eq {n k : ℕ} {t : Fin k → Fin n}
    (ht_inj : Function.Injective t) (α : Fin (multiLeafQuadFan t ht_inj).numCharts)
    {f₀ : MvPolynomial (Fin n) ℂ} (heven : ∀ r : Fin k, ∀ d ∈ f₀.support, Even (d (t r))) :
    (multiLeafQuadFan t ht_inj).chartPullback α
        (rename (Fin.castAdd k) f₀ + ∑ r : Fin k, X (Fin.natAdd n r) ^ 2) =
      aeval (multiLeafPhi t α) (multiHalveCoord t f₀) +
        ∑ r : Fin k, if finToBits α r then X (Fin.natAdd n r)
          else X (Fin.natAdd n r) ^ 2 * X (Fin.castAdd k (t r)) := by
  rw [CrepantToricFan.chartPullback_add, chartPullback_multiLeafQuadFan_partial ht_inj α heven,
    chartPullback_sum_general]
  congr 1; exact Finset.sum_congr rfl fun r _ ↦
    multiLeafQuadFan_chartPullback_X_sq_right ht_inj α r

/-- Closed-form chart `0` pullback on `multiLeafQuadFan`. -/
theorem chartPullback_zero_multiLeafQuadFan_rename_add_sum_sq {n k : ℕ} {t : Fin k → Fin n}
    (ht_inj : Function.Injective t) {f₀ : MvPolynomial (Fin n) ℂ}
    (heven : ∀ r : Fin k, ∀ d ∈ f₀.support, Even (d (t r))) :
    (multiLeafQuadFan t ht_inj).chartPullback 0
        (rename (Fin.castAdd k) f₀ + ∑ r : Fin k, X (Fin.natAdd n r) ^ 2) =
      rename (Fin.castAdd k) (multiHalveCoord t f₀) +
        ∑ r : Fin k, X (Fin.natAdd n r) ^ 2 * X (Fin.castAdd k (t r)) := by
  rw [chartPullback_multiLeafQuadFan_eq ht_inj 0 heven]
  change aeval (multiLeafPhi t (0 : Fin (2 ^ k))) (multiHalveCoord t f₀) +
      ∑ r : Fin k, (if finToBits (0 : Fin (2 ^ k)) r then X (Fin.natAdd n r)
        else X (Fin.natAdd n r) ^ 2 * X (Fin.castAdd k (t r))) = _
  have hphi0 : multiLeafPhi t (0 : Fin (2 ^ k)) = X ∘ Fin.castAdd k := funext fun j ↦ by
    by_cases hj : ∃ r : Fin k, t r = j
    · obtain ⟨r, rfl⟩ := hj; simp [multiLeafPhi_apply_t ht_inj 0 r, finToBits_zero]
    · simp [multiLeafPhi_apply_other t 0 (fun r hr ↦ hj ⟨r, hr⟩)]
  rw [hphi0, ← rename_eq_aeval]
  congr 1; exact Finset.sum_congr rfl fun r _ ↦ by simp [finToBits_zero]

private lemma eval_zero_pderiv_multiHalveCoord {n k : ℕ} {t : Fin k → Fin n}
    (ht_inj : Function.Injective t) {f₀ : MvPolynomial (Fin n) ℂ}
    (heven : ∀ r : Fin k, ∀ d ∈ f₀.support, Even (d (t r))) (r₀ : Fin k)
    (hno_sq : f₀.coeff (Finsupp.single (t r₀) 2) = 0) :
    eval 0 (pderiv (t r₀) (multiHalveCoord t f₀)) = 0 := by
  let fBar₀ := multiHalveCoord t f₀
  have hsingle : Finsupp.single (t r₀) 1 ∉ fBar₀.support := by
    intro hmem
    obtain ⟨d, hd, hd_eq⟩ := multiHalveCoord_support_exists ht_inj f₀ hmem
    have hd_single : d = Finsupp.single (t r₀) 2 := by
      ext j
      have hj := hd_eq j
      by_cases hr : ∃ r : Fin k, t r = j
      · obtain ⟨r, rfl⟩ := hr
        rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨r, rfl⟩).elim)] at hj
        obtain ⟨m, hm⟩ := heven r d hd
        by_cases hrr0 : r = r₀
        · subst hrr0; simp only [Finsupp.single_eq_same] at hj ⊢; omega
        · have hne : t r ≠ t r₀ := fun h ↦ hrr0 (ht_inj h)
          simp only [Finsupp.single_eq_of_ne hne] at hj ⊢; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hr h).elim)] at hj
        have hne : j ≠ t r₀ := fun h ↦ hr ⟨r₀, h.symm⟩
        simp only [Finsupp.single_eq_of_ne hne] at hj ⊢; omega
    subst hd_single; exact notMem_support_iff.mpr hno_sq hd
  change eval 0 (pderiv (t r₀) fBar₀) = 0
  rw [fBar₀.as_sum, map_sum, eval_sum]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [pderiv_monomial, eval_monomial]
  by_cases he0 : e (t r₀) = 0
  · simp [he0]
  · have hne_single : e - Finsupp.single (t r₀) 1 ≠ 0 := fun hsub ↦ by
      have he_eq : e = Finsupp.single (t r₀) 1 := by
        ext j; have hj := DFunLike.congr_fun hsub j
        rw [Finsupp.tsub_apply, Finsupp.coe_zero, Pi.zero_apply] at hj
        by_cases hjt : j = t r₀
        · subst hjt; rw [Finsupp.single_eq_same] at hj ⊢; omega
        · rw [Finsupp.single_eq_of_ne hjt, Nat.sub_zero] at hj
          rw [Finsupp.single_eq_of_ne hjt]; exact hj
      exact hsingle (he_eq ▸ he)
    obtain ⟨j, hj⟩ :
        ∃ j : Fin n, ((e - Finsupp.single (t r₀) (1 : ℕ) : Fin n →₀ ℕ) j) ≠ 0 := by
      by_contra hall; push Not at hall; exact hne_single (Finsupp.ext hall)
    exact mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj) (zero_pow hj))

private lemma eval_aeval_eq {σ τ R : Type*} [CommSemiring R] (f : σ → MvPolynomial τ R)
    (x : τ → R) (p : MvPolynomial σ R) :
    eval x (aeval f p) = eval (fun i ↦ eval x (f i)) p := by
  simpa [aeval_eq_eval] using comp_aeval_apply (f := f) (aeval x) p

private lemma pderiv_multiLeafPhi_of_ne {n k : ℕ} {t : Fin k → Fin n}
    (ht_inj : Function.Injective t) (α : Fin (2 ^ k)) {j : Fin n} {l : Fin (n + k)}
    (h1 : Fin.castAdd k j ≠ l) (h2 : ∀ r : Fin k, t r = j → Fin.natAdd n r ≠ l) :
    pderiv l (multiLeafPhi t α j) = 0 := by
  by_cases hj : ∃ r : Fin k, t r = j
  · obtain ⟨r, rfl⟩ := hj; rw [multiLeafPhi_apply_t ht_inj α r]
    split_ifs <;>
      simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne h1,
        pderiv_X_of_ne (h2 r rfl)]
  · rw [multiLeafPhi_apply_other t α (fun r hr ↦ hj ⟨r, hr⟩), pderiv_X_of_ne h1]

private lemma pderiv_quadTerm_of_ne {n k : ℕ} (t : Fin k → Fin n) (α : Fin (2 ^ k))
    (r : Fin k) {l : Fin (n + k)}
    (h1 : Fin.castAdd k (t r) ≠ l) (h2 : Fin.natAdd n r ≠ l) :
    pderiv l (if finToBits α r then (X (Fin.natAdd n r) : MvPolynomial (Fin (n + k)) ℂ)
      else X (Fin.natAdd n r) ^ 2 * X (Fin.castAdd k (t r))) = 0 := by
  split_ifs <;>
    simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne h1, pderiv_X_of_ne h2]

private lemma pderiv_sqVar_of_ne {n k : ℕ} (t : Fin k → Fin n) (j : Fin n) {l : Fin (n + k)}
    (h1 : Fin.castAdd k j ≠ l) :
    pderiv l (if ∃ r : Fin k, t r = j
      then (X (Fin.castAdd k j) ^ 2 : MvPolynomial (Fin (n + k)) ℂ)
      else X (Fin.castAdd k j)) = 0 := by
  split_ifs <;> simp [Derivation.leibniz_pow, pderiv_X_of_ne h1]

/-- Smoothness of every nonzero chart $\alpha \neq 0$ of `multiLeafQuadFan`. -/
theorem chartPullback_nonzero_multiLeafQuadFan_no_critical_points {n k : ℕ}
    {t : Fin k → Fin n} (ht_inj : Function.Injective t) {f₀ : MvPolynomial (Fin n) ℂ}
    (heven : ∀ r : Fin k, ∀ d ∈ f₀.support, Even (d (t r)))
    (hno_sq : ∀ r : Fin k, f₀.coeff (Finsupp.single (t r) 2) = 0)
    (hnd : (rename (Fin.castAdd k) f₀ +
      ∑ r : Fin k, X (Fin.natAdd n r) ^ 2).IsNonDegenerateAtOrigin)
    {α : Fin (multiLeafQuadFan t ht_inj).numCharts} (hα : α ≠ 0) (x : Fin (n + k) → ℂ) :
    ∃ l : Fin (n + k),
      eval x (pderiv l ((multiLeafQuadFan t ht_inj).chartPullback α
        (rename (Fin.castAdd k) f₀ + ∑ r : Fin k, X (Fin.natAdd n r) ^ 2))) ≠ 0 := by
  classical
  by_contra hall; push Not at hall
  let α' : Fin (2 ^ k) := α
  have hα' : α' ≠ 0 := fun h ↦ hα (Fin.ext (congrArg Fin.val h))
  let fBar₀ := multiHalveCoord t f₀
  let fBase := rename (Fin.castAdd k) f₀ + ∑ r : Fin k, X (Fin.natAdd n r) ^ 2
  let fChart := (multiLeafQuadFan t ht_inj).chartPullback α fBase
  have hfChart_eq : fChart = aeval (multiLeafPhi t α') fBar₀ +
      ∑ r : Fin k, if finToBits α' r then X (Fin.natAdd n r)
        else X (Fin.natAdd n r) ^ 2 * X (Fin.castAdd k (t r)) :=
    chartPullback_multiLeafQuadFan_eq ht_inj α heven
  let u : Fin n → ℂ := fun j ↦ eval x (multiLeafPhi t α' j)
  have hev_phi : (fun j : Fin n ↦ eval x (multiLeafPhi t α' j)) = u := rfl
  have hpd_chart : ∀ l : Fin (n + k), pderiv l fChart =
      (∑ j : Fin n, aeval (multiLeafPhi t α') (pderiv j fBar₀) * pderiv l (multiLeafPhi t α' j)) +
        ∑ r : Fin k, pderiv l (if finToBits α' r then X (Fin.natAdd n r)
          else X (Fin.natAdd n r) ^ 2 * X (Fin.castAdd k (t r))) := fun l ↦ by
    rw [hfChart_eq, map_add, pderiv_aeval, map_sum]
  have hpd_other : ∀ j : Fin n, (∀ r : Fin k, t r ≠ j) →
      eval u (pderiv j fBar₀) = 0 := fun j hj ↦ by
    have h0 := hall (Fin.castAdd k j)
    change eval x (pderiv (Fin.castAdd k j) fChart) = 0 at h0
    rw [hpd_chart, eval_add, eval_sum, eval_sum] at h0
    have hsum1 : (∑ j' : Fin n, eval x (aeval (multiLeafPhi t α') (pderiv j' fBar₀) *
        pderiv (Fin.castAdd k j) (multiLeafPhi t α' j'))) = eval u (pderiv j fBar₀) := by
      rw [Finset.sum_eq_single j]
      · rw [multiLeafPhi_apply_other t α' hj, pderiv_X_self, mul_one, eval_aeval_eq, hev_phi]
      · intro j' _ hjj'
        rw [pderiv_multiLeafPhi_of_ne ht_inj α' (fun h ↦ hjj' (Fin.castAdd_injective n k h))
          (fun r _ ↦ (castAdd_ne_natAdd j r).symm)]; simp
      · intro h; exact absurd (Finset.mem_univ j) h
    have hsum2 : (∑ r : Fin k, eval x (pderiv (Fin.castAdd k j) (if finToBits α' r
        then (X (Fin.natAdd n r) : MvPolynomial (Fin (n + k)) ℂ)
        else X (Fin.natAdd n r) ^ 2 * X (Fin.castAdd k (t r))))) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [pderiv_quadTerm_of_ne t α' r (fun h ↦ hj r (Fin.castAdd_injective n k h))
          (castAdd_ne_natAdd j r).symm]; simp
    rw [hsum1, hsum2, add_zero] at h0; exact h0
  have hpd_t_true : ∀ r : Fin k, finToBits α' r = true →
      x (Fin.natAdd n r) = 0 ∧
      eval u (pderiv (t r) fBar₀) * x (Fin.castAdd k (t r)) ^ 2 + 1 = 0 := fun r hbit ↦ by
    have h_i0 := hall (Fin.castAdd k (t r))
    have h_i1 := hall (Fin.natAdd n r)
    change eval x (pderiv (Fin.castAdd k (t r)) fChart) = 0 at h_i0
    change eval x (pderiv (Fin.natAdd n r) fChart) = 0 at h_i1
    have hi0_eval : eval x (pderiv (Fin.castAdd k (t r)) fChart) =
        eval u (pderiv (t r) fBar₀) * (2 * x (Fin.castAdd k (t r)) * x (Fin.natAdd n r)) := by
      rw [hpd_chart, eval_add, eval_sum, eval_sum]
      have hs1 : (∑ j : Fin n, eval x (aeval (multiLeafPhi t α') (pderiv j fBar₀) *
          pderiv (Fin.castAdd k (t r)) (multiLeafPhi t α' j))) =
          eval u (pderiv (t r) fBar₀) * (2 * x (Fin.castAdd k (t r)) * x (Fin.natAdd n r)) := by
        rw [Finset.sum_eq_single (t r)]
        · rw [multiLeafPhi_apply_t ht_inj α' r]
          simp only [hbit, ↓reduceIte, map_mul, eval_aeval_eq, hev_phi]; congr 1
          rw [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self,
            pderiv_X_of_ne (castAdd_t_ne_natAdd t r r).symm]
          simp [smul_eq_mul]; ring
        · intro j _ hjt
          rw [pderiv_multiLeafPhi_of_ne ht_inj α' (fun h ↦ hjt (Fin.castAdd_injective n k h))
            (fun r' _ ↦ (castAdd_t_ne_natAdd t r r').symm)]; simp
        · intro h; exact absurd (Finset.mem_univ (t r)) h
      have hs2 : (∑ r' : Fin k, eval x (pderiv (Fin.castAdd k (t r)) (if finToBits α' r'
          then (X (Fin.natAdd n r') : MvPolynomial (Fin (n + k)) ℂ)
          else X (Fin.natAdd n r') ^ 2 * X (Fin.castAdd k (t r'))))) = 0 :=
        Finset.sum_eq_zero fun r' _ ↦ by
          by_cases hrr' : r' = r
          · subst r'; simp [hbit, pderiv_X_of_ne (castAdd_t_ne_natAdd t r r).symm]
          · rw [pderiv_quadTerm_of_ne t α' r' (fun h ↦ hrr' (ht_inj (Fin.castAdd_injective n k h)))
              (castAdd_t_ne_natAdd t r r').symm]; simp
      rw [hs1, hs2, add_zero]
    have hi1_eval : eval x (pderiv (Fin.natAdd n r) fChart) =
        eval u (pderiv (t r) fBar₀) * x (Fin.castAdd k (t r)) ^ 2 + 1 := by
      rw [hpd_chart, eval_add, eval_sum, eval_sum]
      have hs1 : (∑ j : Fin n, eval x (aeval (multiLeafPhi t α') (pderiv j fBar₀) *
          pderiv (Fin.natAdd n r) (multiLeafPhi t α' j))) =
          eval u (pderiv (t r) fBar₀) * x (Fin.castAdd k (t r)) ^ 2 := by
        rw [Finset.sum_eq_single (t r)]
        · rw [multiLeafPhi_apply_t ht_inj α' r]
          simp only [hbit, ↓reduceIte, map_mul, eval_aeval_eq, hev_phi]; congr 1
          rw [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self,
            pderiv_X_of_ne (castAdd_t_ne_natAdd t r r)]
          simp [smul_eq_mul]
        · intro j _ hjt
          rw [pderiv_multiLeafPhi_of_ne ht_inj α' (castAdd_ne_natAdd j r)
            (fun r' hr' h ↦ hjt (hr' ▸ congrArg t (natAdd_injective h)))]; simp
        · intro h; exact absurd (Finset.mem_univ (t r)) h
      have hs2 : (∑ r' : Fin k, eval x (pderiv (Fin.natAdd n r) (if finToBits α' r'
          then (X (Fin.natAdd n r') : MvPolynomial (Fin (n + k)) ℂ)
          else X (Fin.natAdd n r') ^ 2 * X (Fin.castAdd k (t r'))))) = 1 := by
        rw [Finset.sum_eq_single r]
        · simp [hbit]
        · intro r' _ hrr'
          rw [pderiv_quadTerm_of_ne t α' r' (castAdd_t_ne_natAdd t r' r)
            (fun h ↦ hrr' (natAdd_injective h))]; simp
        · intro h; exact absurd (Finset.mem_univ r) h
      rw [hs1, hs2]
    rw [hi0_eval] at h_i0; rw [hi1_eval] at h_i1
    have hx_n : x (Fin.natAdd n r) = 0 := by
      have hcomb : 2 * x (Fin.natAdd n r) = 0 := by
        linear_combination 2 * x (Fin.natAdd n r) * h_i1 - x (Fin.castAdd k (t r)) * h_i0
      exact (mul_eq_zero.mp hcomb).resolve_left two_ne_zero
    exact ⟨hx_n, h_i1⟩
  have hpd_t_false : ∀ r : Fin k, finToBits α' r = false →
      x (Fin.castAdd k (t r)) ≠ 0 → eval u (pderiv (t r) fBar₀) = 0 := fun r hbit hx_ne ↦ by
    have h_i0 := hall (Fin.castAdd k (t r))
    have h_i1 := hall (Fin.natAdd n r)
    change eval x (pderiv (Fin.castAdd k (t r)) fChart) = 0 at h_i0
    change eval x (pderiv (Fin.natAdd n r) fChart) = 0 at h_i1
    have hi1_eval : eval x (pderiv (Fin.natAdd n r) fChart) =
        2 * x (Fin.natAdd n r) * x (Fin.castAdd k (t r)) := by
      rw [hpd_chart, eval_add, eval_sum, eval_sum]
      have hs1 : (∑ j : Fin n, eval x (aeval (multiLeafPhi t α') (pderiv j fBar₀) *
          pderiv (Fin.natAdd n r) (multiLeafPhi t α' j))) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          by_cases hjt : j = t r
          · subst hjt; rw [multiLeafPhi_apply_t ht_inj α' r]
            simp only [hbit, Bool.false_eq_true, ↓reduceIte,
              pderiv_X_of_ne (castAdd_t_ne_natAdd t r r), mul_zero, map_zero]
          · rw [pderiv_multiLeafPhi_of_ne ht_inj α' (castAdd_ne_natAdd j r)
              (fun r' hr' h ↦ hjt (hr' ▸ congrArg t (natAdd_injective h)))]; simp
      have hs2 : (∑ r' : Fin k, eval x (pderiv (Fin.natAdd n r) (if finToBits α' r'
          then (X (Fin.natAdd n r') : MvPolynomial (Fin (n + k)) ℂ)
          else X (Fin.natAdd n r') ^ 2 * X (Fin.castAdd k (t r'))))) =
          2 * x (Fin.natAdd n r) * x (Fin.castAdd k (t r)) := by
        rw [Finset.sum_eq_single r]
        · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
          rw [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self,
            pderiv_X_of_ne (castAdd_t_ne_natAdd t r r)]
          simp [smul_eq_mul]; ring
        · intro r' _ hrr'
          rw [pderiv_quadTerm_of_ne t α' r' (castAdd_t_ne_natAdd t r' r)
            (fun h ↦ hrr' (natAdd_injective h))]; simp
        · intro h; exact absurd (Finset.mem_univ r) h
      rw [hs1, hs2, zero_add]
    rw [hi1_eval] at h_i1
    have hx_n : x (Fin.natAdd n r) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp (by rwa [mul_assoc] at h_i1)).resolve_left
        two_ne_zero)).resolve_right hx_ne
    have hi0_eval : eval x (pderiv (Fin.castAdd k (t r)) fChart) =
        eval u (pderiv (t r) fBar₀) + x (Fin.natAdd n r) ^ 2 := by
      rw [hpd_chart, eval_add, eval_sum, eval_sum]
      have hs1 : (∑ j : Fin n, eval x (aeval (multiLeafPhi t α') (pderiv j fBar₀) *
          pderiv (Fin.castAdd k (t r)) (multiLeafPhi t α' j))) =
          eval u (pderiv (t r) fBar₀) := by
        rw [Finset.sum_eq_single (t r)]
        · rw [multiLeafPhi_apply_t ht_inj α' r]
          simp only [hbit, Bool.false_eq_true, ↓reduceIte, pderiv_X_self, mul_one,
            eval_aeval_eq, hev_phi]
        · intro j _ hjt
          rw [pderiv_multiLeafPhi_of_ne ht_inj α' (fun h ↦ hjt (Fin.castAdd_injective n k h))
            (fun r' _ ↦ (castAdd_t_ne_natAdd t r r').symm)]; simp
        · intro h; exact absurd (Finset.mem_univ (t r)) h
      have hs2 : (∑ r' : Fin k, eval x (pderiv (Fin.castAdd k (t r)) (if finToBits α' r'
          then (X (Fin.natAdd n r') : MvPolynomial (Fin (n + k)) ℂ)
          else X (Fin.natAdd n r') ^ 2 * X (Fin.castAdd k (t r'))))) =
          x (Fin.natAdd n r) ^ 2 := by
        rw [Finset.sum_eq_single r]
        · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
          rw [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self,
            pderiv_X_of_ne (castAdd_t_ne_natAdd t r r).symm]; simp
        · intro r' _ hrr'
          rw [pderiv_quadTerm_of_ne t α' r' (fun h ↦ hrr' (ht_inj (Fin.castAdd_injective n k h)))
            (castAdd_t_ne_natAdd t r r').symm]; simp
        · intro h; exact absurd (Finset.mem_univ r) h
      rw [hs1, hs2]
    rw [hi0_eval, hx_n] at h_i0; simpa using h_i0
  let y : Fin (n + k) → ℂ := Fin.addCases
    (fun j ↦ if h : ∃ r : Fin k, t r = j then
      if finToBits α' (Classical.choose h) then 0
      else Classical.choose
        (IsAlgClosed.exists_pow_nat_eq (x (Fin.castAdd k j)) (n := 2) (by decide))
      else x (Fin.castAdd k j))
    (fun _ ↦ 0)
  let ψ : Fin n → MvPolynomial (Fin (n + k)) ℂ :=
    fun j ↦ if ∃ r : Fin k, t r = j then X (Fin.castAdd k j) ^ 2 else X (Fin.castAdd k j)
  have hfBase_eq : fBase = aeval ψ fBar₀ + ∑ r : Fin k, X (Fin.natAdd n r) ^ 2 := by
    change rename (Fin.castAdd k) f₀ + _ = _
    congr 1; conv_lhs =>
      rw [← multiHalveCoord_aeval_sq ht_inj heven, rename_eq_aeval, comp_aeval_apply]
    refine congrArg (fun φ ↦ aeval φ fBar₀) (funext fun j ↦ ?_)
    dsimp only [ψ]; split_ifs <;> simp
  have hev_ψ : (fun j : Fin n ↦ eval y (ψ j)) = u := funext fun j ↦ by
    by_cases hj : ∃ r : Fin k, t r = j
    · obtain ⟨r, rfl⟩ := hj
      have hex : ∃ r' : Fin k, t r' = t r := ⟨r, rfl⟩
      have hch : Classical.choose hex = r := ht_inj (Classical.choose_spec hex)
      simp only [ψ, hex, ↓reduceIte, map_pow, eval_X, u,
        multiLeafPhi_apply_t ht_inj α' r, y, Fin.addCases_left, ↓reduceDIte, hch]
      cases hbit : finToBits α' r
      · simp only [Bool.false_eq_true, ↓reduceIte, eval_X]
        exact Classical.choose_spec
          (IsAlgClosed.exists_pow_nat_eq (x (Fin.castAdd k (t r))) (n := 2) (by decide))
      · simp [(hpd_t_true r hbit).1]
    · simp only [ψ, hj, ↓reduceIte, eval_X, u,
        multiLeafPhi_apply_other t α' (fun r hr ↦ hj ⟨r, hr⟩), y, Fin.addCases_left, ↓reduceDIte]
  have hy_crit : ∀ l : Fin (n + k), eval y (pderiv l fBase) = 0 := fun l ↦ by
    rw [hfBase_eq, map_add, pderiv_aeval, map_sum, eval_add, eval_sum, eval_sum]
    refine Fin.addCases (fun j ↦ ?_) (fun r ↦ ?_) l
    · have hs2 : (∑ r : Fin k, eval y (pderiv (Fin.castAdd k j)
          (X (Fin.natAdd n r) ^ 2 : MvPolynomial (Fin (n + k)) ℂ))) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          simp [Derivation.leibniz_pow, pderiv_X_of_ne (castAdd_ne_natAdd j r).symm]
      rw [hs2, add_zero, Finset.sum_eq_single j]
      · rw [map_mul, eval_aeval_eq, hev_ψ]
        by_cases hj : ∃ r : Fin k, t r = j
        · obtain ⟨r, rfl⟩ := hj
          have hex : ∃ r' : Fin k, t r' = t r := ⟨r, rfl⟩
          have hch : Classical.choose hex = r := ht_inj (Classical.choose_spec hex)
          simp only [ψ, hex, ↓reduceIte]
          rw [Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul, mul_one, pow_one,
            nsmul_eq_mul, map_mul, map_natCast, eval_X]
          dsimp only [y]; simp only [Fin.addCases_left, hex, ↓reduceDIte, hch]
          cases hbit : finToBits α' r
          · by_cases hx0 : x (Fin.castAdd k (t r)) = 0
            · have hw := Classical.choose_spec
                (IsAlgClosed.exists_pow_nat_eq (x (Fin.castAdd k (t r))) (n := 2) (by decide))
              rw [hx0] at hw
              have hw0 : Classical.choose
                  (IsAlgClosed.exists_pow_nat_eq (0 : ℂ) (n := 2) (by decide)) = 0 :=
                eq_zero_of_pow_eq_zero hw
              simp [hx0]
            · simp [hpd_t_false r hbit hx0]
          · simp
        · simp only [ψ, hj, ↓reduceIte, pderiv_X_self, map_one, mul_one]
          exact hpd_other j (fun r hr ↦ hj ⟨r, hr⟩)
      · intro j' _ hjj'
        rw [show ψ j' = if ∃ r : Fin k, t r = j' then X (Fin.castAdd k j') ^ 2
          else X (Fin.castAdd k j') from rfl,
          pderiv_sqVar_of_ne t j' (fun h ↦ hjj' (Fin.castAdd_injective n k h))]; simp
      · intro h; exact absurd (Finset.mem_univ j) h
    · have hs1 : (∑ j : Fin n, eval y (aeval ψ (pderiv j fBar₀) *
          pderiv (Fin.natAdd n r) (ψ j))) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [show ψ j = if ∃ r : Fin k, t r = j then X (Fin.castAdd k j) ^ 2
            else X (Fin.castAdd k j) from rfl,
            pderiv_sqVar_of_ne t j (castAdd_ne_natAdd j r)]; simp
      have hs2 : (∑ r' : Fin k, eval y (pderiv (Fin.natAdd n r)
          (X (Fin.natAdd n r') ^ 2 : MvPolynomial (Fin (n + k)) ℂ))) = 0 :=
        Finset.sum_eq_zero fun r' _ ↦ by
          by_cases hrr' : r' = r
          · subst r'; simp [Derivation.leibniz_pow, nsmul_eq_mul, y, Fin.addCases_right]
          · simp [Derivation.leibniz_pow, pderiv_X_of_ne (fun h ↦ hrr' (natAdd_injective h))]
      rw [hs1, hs2, zero_add]
  have hy0 : y = 0 := hnd.eq_zero_of_pderiv hy_crit
  have hu0 : u = 0 := by
    rw [← hev_ψ, hy0]; funext j; dsimp only [ψ]; split_ifs <;> simp
  obtain ⟨r₀, hr₀⟩ := exists_finToBits_eq_true_of_ne_zero hα'
  have h1 := (hpd_t_true r₀ hr₀).2
  rw [hu0, eval_zero_pderiv_multiHalveCoord ht_inj heven r₀ (hno_sq r₀), zero_mul, zero_add] at h1
  exact one_ne_zero h1

end MultiLeafActionAndFan

end Papers.arxiv_2405_17091
