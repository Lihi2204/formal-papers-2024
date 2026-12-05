module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhixon Macías, Reyes Ortiz, "A note on the
   Macías topology", arXiv:2411.06670, https://arxiv.org/abs/2411.06670. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06670.ClosureProperties
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Ring Isomorphisms and Homeomorphisms of Macías Spaces

This module formalizes Section 5 of Jhixon Macías and Reyes Ortiz,
*A note on the Macías topology* (`arXiv:2411.06670`):

1. **Functoriality of the comaximality basis and spaces**:
   - A ring isomorphism $\phi : R \simeq+* S$ satisfies
     $r \in \sigma_k \iff \phi(r) \in \sigma_{\phi(k)}$ and $\phi(\sigma_k) = \sigma_{\phi(k)}$,
     hence induces homeomorphisms $\widetilde{M(R)} \simeqₜ \widetilde{M(S)}$ and
     $M(R) \simeqₜ M(S)$.
   - Consequently, for any ring homomorphism $h : R \to+* S$,
     $\widetilde{M(R / \ker h)} \simeqₜ \widetilde{M(\mathrm{range}(h))}$.
2. **Counterexample to the converse on $M(\mathbb{Z})$**:
   - The transposition swapping $2$ and $4$ on $M(\mathbb{Z})$ is a self-homeomorphism that is not
     induced by any ring isomorphism of $\mathbb{Z}$.
3. **Preservation of unit sets under homeomorphisms**:
   - Every homeomorphism $h : \widetilde{M(R)} \simeqₜ \widetilde{M(S)}$ satisfies
     $h(R^\times) = S^\times$.

## Main declarations

- `Papers.arxiv_2411_06670.mem_comaximalSet_ringEquiv_iff`,
  `Papers.arxiv_2411_06670.image_comaximalSet_ringEquiv`,
  `Papers.arxiv_2411_06670.maciasHomeomorphOfRingEquiv`,
  `Papers.arxiv_2411_06670.nonzeroMaciasHomeomorphOfRingEquiv`,
  `Papers.arxiv_2411_06670.maciasHomeomorphQuotientKerRange`,
  `Papers.arxiv_2411_06670.swapTwoFour`,
  `Papers.arxiv_2411_06670.swapTwoFour_not_ringEquiv`,
  `Papers.arxiv_2411_06670.homeomorph_image_unitSet`.

## Source correspondence

- Specification file: `mtii.tex` (Section 5, lines 430–538):
  - `\label{lemaiso1}`: `mem_comaximalSet_ringEquiv_iff`, `image_comaximalSet_ringEquiv`.
  - `\label{thisoI}`: `maciasHomeomorphOfRingEquiv`, `nonzeroMaciasHomeomorphOfRingEquiv`.
  - Unnumbered corollary (line 493): `maciasHomeomorphQuotientKerRange`.
  - Unnumbered example (line 498): `swapTwoFour`, `swapTwoFour_not_ringEquiv`.
  - Unnumbered theorem (line 512): `homeomorph_image_unitSet`.

## Formalization Notes

None in Section 5.
-/

@[expose] public section

namespace Papers.arxiv_2411_06670

open Set Topology

section Functoriality

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Lemma `\ref{lemaiso1}`, membership equivalence: for a ring isomorphism $\phi : R \simeq+* S$,
$r \in \sigma_k$ if and only if $\phi(r) \in \sigma_{\phi(k)}$. -/
theorem mem_comaximalSet_ringEquiv_iff (ϕ : R ≃+* S) (r k : R) :
    r ∈ comaximalSet k ↔ ϕ r ∈ comaximalSet (ϕ k) := by
  rw [mem_comaximalSet_iff, mem_comaximalSet_iff]
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨ϕ a, ϕ b, ?_⟩
    calc ϕ a * ϕ k + ϕ b * ϕ r = ϕ (a * k + b * r) := by simp
      _ = ϕ 1 := by rw [hab]
      _ = 1 := map_one ϕ
  · rintro ⟨a, b, hab⟩
    refine ⟨ϕ.symm a, ϕ.symm b, ?_⟩
    calc ϕ.symm a * k + ϕ.symm b * r
        = ϕ.symm (a * ϕ k + b * ϕ r) := by simp
      _ = ϕ.symm 1 := by rw [hab]
      _ = 1 := map_one ϕ.symm

/-- Lemma `\ref{lemaiso1}`, image identity: $\phi(\sigma_k) = \sigma_{\phi(k)}$. -/
theorem image_comaximalSet_ringEquiv (ϕ : R ≃+* S) (k : R) :
    ϕ '' comaximalSet k = comaximalSet (ϕ k) := by
  ext s
  simp only [mem_image]
  constructor
  · rintro ⟨r, hrk, rfl⟩
    exact (mem_comaximalSet_ringEquiv_iff ϕ r k).mp hrk
  · intro hs
    refine ⟨ϕ.symm s, ?_, ϕ.apply_symm_apply s⟩
    rw [mem_comaximalSet_ringEquiv_iff ϕ, ϕ.apply_symm_apply]
    exact hs

lemma continuous_maciasOfRingEquiv (ϕ : R ≃+* S) :
    Continuous (fun x : MaciasSpace R ↦ (⟨ϕ x.val⟩ : MaciasSpace S)) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_maciasSpace_iff] at hU ⊢
  intro x hxU
  obtain ⟨s, hxs, hsU⟩ := hU ⟨ϕ x.val⟩ hxU
  refine ⟨ϕ.symm s, ?_, ?_⟩
  · rw [mem_comaximalSet_ringEquiv_iff ϕ, ϕ.apply_symm_apply]
    exact hxs
  · intro y hy
    apply hsU
    change ϕ y.val ∈ comaximalSet s
    have hy' : ϕ y.val ∈ comaximalSet (ϕ (ϕ.symm s)) :=
      (mem_comaximalSet_ringEquiv_iff ϕ y.val (ϕ.symm s)).mp hy
    rwa [ϕ.apply_symm_apply] at hy'

/-- Theorem `\ref{thisoI}` for $\widetilde{M(R)}$: a ring isomorphism $\phi : R \simeq+* S$
induces a homeomorphism $\widetilde{M(R)} \simeqₜ \widetilde{M(S)}$. -/
def maciasHomeomorphOfRingEquiv (ϕ : R ≃+* S) : MaciasSpace R ≃ₜ MaciasSpace S where
  toFun x := ⟨ϕ x.val⟩
  invFun y := ⟨ϕ.symm y.val⟩
  left_inv x := by ext; exact ϕ.symm_apply_apply x.val
  right_inv y := by ext; exact ϕ.apply_symm_apply y.val
  continuous_toFun := continuous_maciasOfRingEquiv ϕ
  continuous_invFun := continuous_maciasOfRingEquiv ϕ.symm

@[simp, grind =]
theorem maciasHomeomorphOfRingEquiv_apply (ϕ : R ≃+* S) (x : MaciasSpace R) :
    (maciasHomeomorphOfRingEquiv ϕ x).val = ϕ x.val := rfl

@[simp, grind =]
theorem maciasHomeomorphOfRingEquiv_symm_apply (ϕ : R ≃+* S) (y : MaciasSpace S) :
    ((maciasHomeomorphOfRingEquiv ϕ).symm y).val = ϕ.symm y.val := rfl

lemma continuous_nonzeroMaciasOfRingEquiv [Nontrivial R] [NoZeroDivisors R]
    [Nontrivial S] [NoZeroDivisors S] (ϕ : R ≃+* S) :
    Continuous (fun x : NonzeroMaciasSpace R ↦
      (⟨ϕ x.val, map_ne_zero_iff ϕ ϕ.injective |>.mpr x.ne_zero⟩ : NonzeroMaciasSpace S)) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_nonzeroMaciasSpace_iff] at hU ⊢
  intro x hxU
  obtain ⟨k, hxk, hkU⟩ := hU ⟨ϕ x.val, map_ne_zero_iff ϕ ϕ.injective |>.mpr x.ne_zero⟩ hxU
  let k' : NonzeroMaciasSpace R :=
    ⟨ϕ.symm k.val, map_ne_zero_iff ϕ.symm ϕ.symm.injective |>.mpr k.ne_zero⟩
  refine ⟨k', ?_, ?_⟩
  · rw [mem_nonzeroComaximalSet_iff, mem_comaximalSet_ringEquiv_iff ϕ, ϕ.apply_symm_apply]
    exact hxk
  · intro y hy
    apply hkU
    rw [mem_nonzeroComaximalSet_iff]
    have hy' : ϕ y.val ∈ comaximalSet (ϕ k'.val) :=
      (mem_comaximalSet_ringEquiv_iff ϕ y.val k'.val).mp hy
    simpa [k'] using hy'

/-- Theorem `\ref{thisoI}` for $M(R)$: a ring isomorphism $\phi : R \simeq+* S$ induces a
homeomorphism $M(R) \simeqₜ M(S)$. -/
def nonzeroMaciasHomeomorphOfRingEquiv [Nontrivial R] [NoZeroDivisors R]
    [Nontrivial S] [NoZeroDivisors S] (ϕ : R ≃+* S) :
    NonzeroMaciasSpace R ≃ₜ NonzeroMaciasSpace S where
  toFun x := ⟨ϕ x.val, map_ne_zero_iff ϕ ϕ.injective |>.mpr x.ne_zero⟩
  invFun y := ⟨ϕ.symm y.val, map_ne_zero_iff ϕ.symm ϕ.symm.injective |>.mpr y.ne_zero⟩
  left_inv x := by ext; exact ϕ.symm_apply_apply x.val
  right_inv y := by ext; exact ϕ.apply_symm_apply y.val
  continuous_toFun := continuous_nonzeroMaciasOfRingEquiv ϕ
  continuous_invFun := continuous_nonzeroMaciasOfRingEquiv ϕ.symm

@[simp, grind =]
theorem nonzeroMaciasHomeomorphOfRingEquiv_apply [Nontrivial R] [NoZeroDivisors R]
    [Nontrivial S] [NoZeroDivisors S] (ϕ : R ≃+* S) (x : NonzeroMaciasSpace R) :
    (nonzeroMaciasHomeomorphOfRingEquiv ϕ x).val = ϕ x.val := rfl

/-- Unnumbered corollary (Section 5, line 493): for any ring homomorphism $h : R \to+* S$,
$\widetilde{M(R / \ker h)} \simeqₜ \widetilde{M(\mathrm{range}(h))}$. -/
noncomputable def maciasHomeomorphQuotientKerRange (h : R →+* S) :
    MaciasSpace (R ⧸ RingHom.ker h) ≃ₜ MaciasSpace h.range :=
  maciasHomeomorphOfRingEquiv (RingHom.quotientKerEquivRange h)

end Functoriality

section TranspositionCounterexample

/-- Underlying integer bijection swapping `2` and `4` and fixing all other integers. -/
def swapTwoFourFun (n : ℤ) : ℤ :=
  if n = 2 then 4 else if n = 4 then 2 else n

lemma swapTwoFourFun_involutive : Function.Involutive swapTwoFourFun := by
  intro n
  unfold swapTwoFourFun
  split_ifs <;> omega

lemma swapTwoFourFun_ne_zero {n : ℤ} (hn : n ≠ 0) : swapTwoFourFun n ≠ 0 := by
  unfold swapTwoFourFun
  split_ifs <;> omega

private lemma isCoprime_two_iff_four (k : ℤ) : IsCoprime k 2 ↔ IsCoprime k 4 := by
  have h4 : (4 : ℤ) = 2 * 2 := by norm_num
  rw [h4, IsCoprime.mul_right_iff, and_self]

private lemma mem_comaximalSet_swapTwoFourFun (k n : ℤ) :
    swapTwoFourFun n ∈ comaximalSet k ↔ n ∈ comaximalSet k := by
  rw [mem_comaximalSet_iff, mem_comaximalSet_iff]
  unfold swapTwoFourFun
  split_ifs with h2 h4
  · subst h2
    exact (isCoprime_two_iff_four k).symm
  · subst h4
    exact isCoprime_two_iff_four k
  · exact Iff.rfl

lemma continuous_swapTwoFour :
    Continuous (fun x : NonzeroMaciasSpace ℤ ↦
      (⟨swapTwoFourFun x.val, swapTwoFourFun_ne_zero x.ne_zero⟩ : NonzeroMaciasSpace ℤ)) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_nonzeroMaciasSpace_iff] at hU ⊢
  intro x hxU
  obtain ⟨k, hxk, hkU⟩ := hU ⟨swapTwoFourFun x.val, swapTwoFourFun_ne_zero x.ne_zero⟩ hxU
  refine ⟨k, ?_, ?_⟩
  · rw [mem_nonzeroComaximalSet_iff] at hxk ⊢
    exact (mem_comaximalSet_swapTwoFourFun k.val x.val).mp hxk
  · intro y hy
    apply hkU
    rw [mem_nonzeroComaximalSet_iff] at hy ⊢
    exact (mem_comaximalSet_swapTwoFourFun k.val y.val).mpr hy

/-- Unnumbered example (Section 5, line 498): the map $h : M(\mathbb{Z}) \to M(\mathbb{Z})$
swapping $2$ and $4$ and fixing all other nonzero integers is a self-homeomorphism of
$M(\mathbb{Z})$. -/
def swapTwoFour : NonzeroMaciasSpace ℤ ≃ₜ NonzeroMaciasSpace ℤ where
  toFun x := ⟨swapTwoFourFun x.val, swapTwoFourFun_ne_zero x.ne_zero⟩
  invFun x := ⟨swapTwoFourFun x.val, swapTwoFourFun_ne_zero x.ne_zero⟩
  left_inv x := by ext; exact swapTwoFourFun_involutive x.val
  right_inv x := by ext; exact swapTwoFourFun_involutive x.val
  continuous_toFun := continuous_swapTwoFour
  continuous_invFun := continuous_swapTwoFour

/-- Unnumbered example (Section 5, line 498): `swapTwoFour` is not induced by any ring
automorphism of $\mathbb{Z}$. -/
theorem swapTwoFour_not_ringEquiv :
    ∀ ϕ : ℤ ≃+* ℤ, ∃ x : NonzeroMaciasSpace ℤ, (swapTwoFour x).val ≠ ϕ x.val := by
  intro ϕ
  refine ⟨⟨2, by decide⟩, ?_⟩
  have h2 : ϕ 2 = 2 := map_ofNat ϕ 2
  have hswap : (swapTwoFour ⟨2, by decide⟩).val = 4 := rfl
  rw [hswap, h2]
  decide

end TranspositionCounterexample

section PreservationOfUnits

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma closure_singleton_eq_univ_iff_isUnit (x : R) :
    closure ({(⟨x⟩ : MaciasSpace R)} : Set (MaciasSpace R)) = Set.univ ↔ IsUnit x := by
  constructor
  · intro huniv
    by_contra hnu
    have h1 : (⟨1⟩ : MaciasSpace R) ∈ closure ({(⟨x⟩ : MaciasSpace R)} : Set (MaciasSpace R)) := by
      rw [huniv]
      trivial
    rw [mem_closure_maciasSpace_iff] at h1
    simp only [mem_singleton_iff, exists_eq_left] at h1
    have hxx : x ∈ comaximalSet x := h1 x (one_mem_comaximalSet x)
    exact hnu (isCoprime_self.mp (mem_comaximalSet_iff.mp hxx))
  · exact closure_singleton_eq_univ_of_isUnit

/-- Final unnumbered theorem (Section 5, line 512): every homeomorphism
$h : \widetilde{M(R)} \simeqₜ \widetilde{M(S)}$ maps $R^\times$ onto $S^\times$. -/
theorem homeomorph_image_unitSet (h : MaciasSpace R ≃ₜ MaciasSpace S) :
    h '' unitSet R = unitSet S := by
  ext y
  simp only [mem_image, mem_unitSet_iff]
  constructor
  · rintro ⟨x, hxu, rfl⟩
    rw [← closure_singleton_eq_univ_iff_isUnit] at hxu ⊢
    have hcl : closure ({h x} : Set (MaciasSpace S)) =
        h '' closure ({x} : Set (MaciasSpace R)) := by
      rw [← image_singleton, ← h.image_closure]
    rw [hcl, hxu, Set.image_univ, Set.range_eq_univ.mpr h.surjective]
  · intro hyu
    refine ⟨h.symm y, ?_, h.apply_symm_apply y⟩
    rw [← closure_singleton_eq_univ_iff_isUnit] at hyu ⊢
    have hcl : closure ({h.symm y} : Set (MaciasSpace R)) =
        h.symm '' closure ({y} : Set (MaciasSpace S)) := by
      rw [← image_singleton, ← h.symm.image_closure]
    rw [hcl, hyu, Set.image_univ, Set.range_eq_univ.mpr h.symm.surjective]

end PreservationOfUnits

end Papers.arxiv_2411_06670
