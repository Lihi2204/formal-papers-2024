module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, Armando Reyes, "Smooth
   geometry of skew PBW extensions over commutative polynomial rings I", arXiv:2409.18947,
   https://arxiv.org/abs/2409.18947v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18947.AutoLift

/-!
# Two-Variable Skew PBW Leibniz Reduction and General Engine (Section 4)

Formalizes the general two-variable `k[t₁, t₂]` skew PBW Leibniz reduction and automorphism/
smoothness engine from Section 4 of Andrés Rubiano and Armando Reyes, *Smooth geometry of skew PBW
extensions over commutative polynomial rings I* (`arXiv:2409.18947v1`):

- `twoVar_leibniz_reduction` (Section 4.1, `L1517–1592`): any general two-variable skew PBW
  extension over `k[t₁, t₂]` (`[CharZero k]`) admitting `dt₁, dt₂` satisfying the twisted
  Leibniz rule must have off-diagonal matrix entries `a_{ijl} = 0` (`j ≠ l`), invertible diagonal
  entries `a_{ijj} ∈ kˣ`, and scalar `p_i, c_{i,j}, q_{i,j}^{(0)}, q_{i,j}^{(r)} ∈ k`.
- `TwoVarNuTConds` and `TwoVarNuXConds`: necessary and sufficient conditions for simultaneous
  extension of `ν_{t₁}, ν_{t₂}, ν_{x_s}` (`s : Fin n`) to commuting algebra automorphisms.
- `twoVar_458_iff`: equivalence between the exact extension equation and `(4.58)` under `(4.56)`
  and `(4.57)`.
- `twoVar_nuT_extends_iff`, `twoVar_nuX_extends_iff`, `twoVar_nu_comm_tt`, `twoVar_nu_comm_tx`,
  `twoVar_nu_comm_xx`, `twoVar_auto_of_conds`, and `twoVar_isDifferentiallySmooth_of_conds`.
-/

public section

namespace Papers.arxiv_2409_18947

open DifferentialCalculus MvPolynomial SkewPBW

section Helpers

private lemma finsupp_finset_sum_apply_tv {α β κ : Type*} [AddCommMonoid β] (s : Finset κ)
    (f : κ → α →₀ β) (a : α) : (∑ c ∈ s, f c) a = ∑ c ∈ s, f c a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, Finsupp.add_apply, ih]

private lemma algebraMap_injective_of_spbw {k R A : Type*} [Field k] [Ring R] [Nontrivial R]
    [Algebra k R] [Ring A] [Algebra k A] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) :
    Function.Injective (algebraMap k A) := by
  have h10 : (1 : A) ≠ 0 := fun h0 ↦ one_ne_zero (h.injective (by simpa using h0))
  have : Nontrivial A := ⟨⟨1, 0, h10⟩⟩
  exact RingHom.injective (algebraMap k A)

private lemma mv2_eq_C_of_pderiv_eq_zero {k : Type*} [Field k] [CharZero k]
    (f : MvPolynomial (Fin 2) k) (hpd : ∀ l : Fin 2, MvPolynomial.pderiv l f = 0) :
    ∃ c : k, f = MvPolynomial.C c := by
  refine ⟨f.coeff 0, ?_⟩
  ext s
  rw [MvPolynomial.coeff_C]
  split_ifs with hs
  · subst hs; rfl
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.mpr (Ne.symm hs)
    have hls : 1 ≤ s l := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hl))
    let s' : Fin 2 →₀ ℕ := s - Finsupp.single l 1
    have hs_eq : s' + Finsupp.single l 1 = s := by
      ext j; by_cases hj : j = l <;> simp [s', hj, hls]
    have hcoeff := congrArg (fun q : MvPolynomial (Fin 2) k ↦ q.coeff s') (hpd l)
    rw [MvPolynomial.coeff_pderiv, hs_eq, AddMonoidAlgebra.coeff_zero] at hcoeff
    have hnz : ((s' l : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (s' l)
    exact (mul_eq_zero.mp hcoeff).resolve_right hnz

private lemma mvPoly_mul_var_eq {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x)
    (f0 : MvPolynomial (Fin 2) k) (f1 : Fin n → MvPolynomial (Fin 2) k) :
    ι f0 + ∑ r : Fin n, ι (f1 r) * x r = 0 ↔ f0 = 0 ∧ ∀ r : Fin n, f1 r = 0 := by
  constructor
  · intro heq
    have hcoord := congrArg h.coords heq
    have hι0 : h.coords (ι f0) = Finsupp.single 0 f0 := h.coords_ι f0
    have hι1 : ∀ r : Fin n,
        h.coords (ι (f1 r) * x r) = Finsupp.single (Finsupp.single r 1) (f1 r) := fun r ↦ by
      rw [← monomial_single_one x r]; exact h.coords_ι_mul_monomial (f1 r) _
    rw [h.coords_add, h.coords_finset_sum, h.coords_zero, hι0] at hcoord
    simp_rw [hι1] at hcoord
    have hne : ∀ r : Fin n, (Finsupp.single r 1 : Fin n →₀ ℕ) ≠ 0 := fun r h0 ↦ by
      have hr := congrArg (fun f : Fin n →₀ ℕ ↦ f r) h0; simp at hr
    have hf0 : f0 = 0 := by
      have h0 := congrArg (fun g : (Fin n →₀ ℕ) →₀ MvPolynomial (Fin 2) k ↦ g 0) hcoord
      rw [Finsupp.add_apply, finsupp_finset_sum_apply_tv, Finsupp.zero_apply] at h0
      simpa [hne] using h0
    refine ⟨hf0, fun r ↦ ?_⟩
    have hr :=
      congrArg (fun g : (Fin n →₀ ℕ) →₀ MvPolynomial (Fin 2) k ↦ g (Finsupp.single r 1)) hcoord
    have hs : ∀ m : Fin n,
        (Finsupp.single m 1 : Fin n →₀ ℕ) = Finsupp.single r 1 ↔ m = r := fun m ↦
      ⟨fun hm ↦ by by_contra hmr; have := congrArg (fun f ↦ f m) hm; simp [hmr] at this,
        fun hm ↦ hm ▸ rfl⟩
    rw [Finsupp.add_apply, finsupp_finset_sum_apply_tv, Finsupp.zero_apply] at hr
    simpa [(hne r).symm, Finsupp.single_apply, hs] using hr
  · rintro ⟨rfl, hf1⟩
    simp [hf1]

private lemma mvPoly_mul_var_deg2_eq {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) {i j : Fin n} (hij : i < j)
    (fc f0 : MvPolynomial (Fin 2) k) (fr : Fin n → MvPolynomial (Fin 2) k)
    (heq : ι fc * (x i * x j) + ι f0 + ∑ r : Fin n, ι (fr r) * x r = 0) :
    fc = 0 ∧ f0 = 0 ∧ ∀ r : Fin n, fr r = 0 := by
  let α2 : Fin n →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1
  have hle : ∀ m : Fin n, (Finsupp.single j 1 : Fin n →₀ ℕ) m ≠ 0 → i ≤ m := fun m hm ↦ by
    have hmj : m = j := by by_contra hne; simp [hne] at hm
    exact hmj ▸ hij.le
  have hxij : x i * x j = monomial x α2 := by
    rw [← monomial_single_one x j, mul_monomial_of_le x hle]
  have hdeg2 : α2.degree = 2 := by
    simp [α2, map_add]
  have hne20 : α2 ≠ 0 := fun h0 ↦ by simp [h0] at hdeg2
  have hne21 : ∀ r : Fin n, α2 ≠ Finsupp.single r 1 := fun r h0 ↦ by
    have hd := congrArg Finsupp.degree h0
    simp only [hdeg2, Finsupp.degree_single] at hd
    omega
  have hne10 : ∀ r : Fin n, (Finsupp.single r 1 : Fin n →₀ ℕ) ≠ 0 := fun r h0 ↦ by
    have hr := congrArg (fun f : Fin n →₀ ℕ ↦ f r) h0; simp at hr
  have hcoord := congrArg h.coords heq
  have hιc : h.coords (ι fc * (x i * x j)) = Finsupp.single α2 fc := by
    rw [hxij]; exact h.coords_ι_mul_monomial fc α2
  have hι0 : h.coords (ι f0) = Finsupp.single 0 f0 := h.coords_ι f0
  have hιr : ∀ r : Fin n,
      h.coords (ι (fr r) * x r) = Finsupp.single (Finsupp.single r 1) (fr r) := fun r ↦ by
    rw [← monomial_single_one x r]; exact h.coords_ι_mul_monomial (fr r) _
  rw [h.coords_add, h.coords_add, h.coords_finset_sum, h.coords_zero, hιc, hι0] at hcoord
  simp_rw [hιr] at hcoord
  have hfc : fc = 0 := by
    have h2 := congrArg (fun g : (Fin n →₀ ℕ) →₀ MvPolynomial (Fin 2) k ↦ g α2) hcoord
    rw [Finsupp.add_apply, Finsupp.add_apply, finsupp_finset_sum_apply_tv,
      Finsupp.zero_apply] at h2
    simpa [hne20, hne21] using h2
  have hf0 : f0 = 0 := by
    have h0 := congrArg (fun g : (Fin n →₀ ℕ) →₀ MvPolynomial (Fin 2) k ↦ g 0) hcoord
    rw [Finsupp.add_apply, Finsupp.add_apply, finsupp_finset_sum_apply_tv,
      Finsupp.zero_apply] at h0
    simpa [hne20.symm, hne10] using h0
  refine ⟨hfc, hf0, fun r ↦ ?_⟩
  have hr :=
    congrArg (fun g : (Fin n →₀ ℕ) →₀ MvPolynomial (Fin 2) k ↦ g (Finsupp.single r 1)) hcoord
  have hs : ∀ m : Fin n,
      (Finsupp.single m 1 : Fin n →₀ ℕ) = Finsupp.single r 1 ↔ m = r := fun m ↦
    ⟨fun hm ↦ by by_contra hmr; have := congrArg (fun f ↦ f m) hm; simp [hmr] at this,
      fun hm ↦ hm ▸ rfl⟩
  rw [Finsupp.add_apply, Finsupp.add_apply, finsupp_finset_sum_apply_tv,
    Finsupp.zero_apply] at hr
  simpa [(hne21 r).symm, (hne10 r).symm, Finsupp.single_apply, hs] using hr

private lemma algebraMap_mul_var_eq_tv {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (c0 : k) (c1 : Fin n → k) :
    algebraMap k A c0 + ∑ l : Fin n, algebraMap k A (c1 l) * x l = 0 ↔
      c0 = 0 ∧ ∀ l : Fin n, c1 l = 0 := by
  have hCi : ∀ t : k, algebraMap k A t = ι (MvPolynomial.C t) := fun t ↦ by
    rw [← MvPolynomial.algebraMap_eq, ι.commutes]
  simp_rw [hCi]
  rw [mvPoly_mul_var_eq h]
  simp only [MvPolynomial.C_eq_zero]

end Helpers

section LeibnizReduction

/-- Section 4.1 Leibniz reduction (`L1517–1592`) for arbitrary generator count `n : ℕ`:
any `IsTwoVarSkewPBWGeneral` extension over `k[t₁, t₂]` (`[CharZero k]`) with nonzero `c_{i,j}`,
injective `σ_i`, and twisted derivations `dt_l` (`l : Fin 2`) satisfying `dt_l(x_i) = 0` and
`dt_l(ι f) = ι(∂_{t_l} f)` reduces to diagonal invertible `a_{ijj} ∈ kˣ` (`a_{ijl} = 0` for
`j ≠ l`) and scalar `p_i, c_{i,j}, q_{i,j}^{(0)}, q_{i,j}^{(r)} ∈ k`, i.e., `IsTwoVarSkewPBW`. -/
theorem twoVar_leibniz_reduction {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x}
    {a : Fin n → Fin 2 → Fin 2 → k} {b : Fin n → Fin 2 → k}
    {p : Fin n → MvPolynomial (Fin 2) k}
    {c q0 : Fin n → Fin n → MvPolynomial (Fin 2) k}
    {qk : Fin n → Fin n → Fin n → MvPolynomial (Fin 2) k}
    (hs : IsTwoVarSkewPBWGeneral h a b p c q0 qk)
    (hc_ne : ∀ i j : Fin n, i < j → c i j ≠ 0)
    (hσ_inj : ∀ i : Fin n, Function.Injective (h.sigmaAlgHom i))
    (dt : Fin 2 → (A →ₗ[k] A)) (νt : Fin 2 → (A →ₐ[k] A))
    (hdt_leib : ∀ (l : Fin 2) (u v : A), dt l (u * v) = dt l u * v + νt l u * dt l v)
    (hdt_ι : ∀ (l : Fin 2) (f : MvPolynomial (Fin 2) k),
      dt l (ι f) = ι (MvPolynomial.pderiv l f))
    (hdt_x : ∀ (l : Fin 2) (i : Fin n), dt l (x i) = 0) :
    (∀ (i : Fin n) (j l : Fin 2), j ≠ l → a i j l = 0) ∧
    ∃ (a' : Fin n → Fin 2 → kˣ) (p' : Fin n → k) (c' : Fin n → Fin n → kˣ)
      (q0' : Fin n → Fin n → k) (qk' : Fin n → Fin n → Fin n → k),
      (∀ i j, (a' i j : k) = a i j j) ∧
      (∀ i, p i = MvPolynomial.C (p' i)) ∧
      (∀ i j, i < j → c i j = MvPolynomial.C (c' i j : k)) ∧
      (∀ i j, i < j → q0 i j = MvPolynomial.C (q0' i j)) ∧
      (∀ i j r, i < j → qk i j r = MvPolynomial.C (qk' i j r)) ∧
      IsTwoVarSkewPBW h a' b p' c' q0' qk' := by
  rcases (isTwoVarSkewPBWGeneral_iff h a b p c q0 qk).mp hs with ⟨hsσ, hsδ, hsxx⟩
  have hrel_t : ∀ (i : Fin n) (j l : Fin 2), j ≠ l →
      a i j l = 0 ∧ MvPolynomial.pderiv l (p i) = 0 := fun i j l hjl ↦ by
    have hmul := h.mul_ι_eq i (MvPolynomial.X j)
    rw [← h.sigmaAlgHom_apply i, ← h.sigmaDerivation_apply i, hsσ i j, hsδ i j] at hmul
    have hd := congrArg (dt l) hmul
    change dt l (x i * ι (MvPolynomial.X j)) =
      dt l (ι (MvPolynomial.C (a i j 0) * MvPolynomial.X 0 +
        MvPolynomial.C (a i j 1) * MvPolynomial.X 1 + MvPolynomial.C (b i j)) * x i +
          ι (p i)) at hd
    rw [hdt_leib l, hdt_x l i, zero_mul, zero_add, hdt_ι l, MvPolynomial.pderiv_X_of_ne hjl,
      map_zero, mul_zero, map_add, hdt_leib l, hdt_ι l, hdt_x l i, mul_zero, add_zero, hdt_ι l]
      at hd
    have hpd : MvPolynomial.pderiv l (MvPolynomial.C (a i j 0) * MvPolynomial.X 0 +
        MvPolynomial.C (a i j 1) * MvPolynomial.X 1 + MvPolynomial.C (b i j)) =
        MvPolynomial.C (a i j l) := by
      fin_cases l <;> simp [MvPolynomial.pderiv_X]
    rw [hpd] at hd
    let f1 : Fin n → MvPolynomial (Fin 2) k := fun r ↦ if r = i then MvPolynomial.C (a i j l) else 0
    have hsum : ι (MvPolynomial.pderiv l (p i)) + ∑ r : Fin n, ι (f1 r) * x r = 0 := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun r _ hri ↦ by simp [f1, hri])]
      simpa [f1, add_comm] using hd.symm
    obtain ⟨hp0, ha⟩ := (mvPoly_mul_var_eq h _ f1).mp hsum
    have hai := ha i
    simp only [f1, ↓reduceIte, MvPolynomial.C_eq_zero] at hai
    exact ⟨hai, hp0⟩
  have h_off : ∀ (i : Fin n) (j l : Fin 2), j ≠ l → a i j l = 0 := fun i j l hjl ↦
    (hrel_t i j l hjl).1
  have hp_pd : ∀ (i : Fin n) (l : Fin 2), MvPolynomial.pderiv l (p i) = 0 := fun i l ↦ by
    fin_cases l
    · exact (hrel_t i 1 0 (by decide)).2
    · exact (hrel_t i 0 1 (by decide)).2
  have hp_C : ∀ i : Fin n, ∃ c₀ : k, p i = MvPolynomial.C c₀ := fun i ↦
    mv2_eq_C_of_pderiv_eq_zero (p i) (hp_pd i)
  choose p' hp' using hp_C
  have hrel_xx : ∀ (i j : Fin n), i < j → ∀ l : Fin 2,
      MvPolynomial.pderiv l (c i j) = 0 ∧ MvPolynomial.pderiv l (q0 i j) = 0 ∧
        ∀ r : Fin n, MvPolynomial.pderiv l (qk i j r) = 0 := fun i j hij l ↦ by
    have hd := congrArg (dt l) (hsxx i j hij)
    have hdt_xx : dt l (x j * x i) = 0 := by
      rw [hdt_leib l, hdt_x l j, hdt_x l i, zero_mul, mul_zero, add_zero]
    have hdt_xij : dt l (x i * x j) = 0 := by
      rw [hdt_leib l, hdt_x l i, hdt_x l j, zero_mul, mul_zero, add_zero]
    have hdt_sum : (dt l (∑ r : Fin n, ι (qk i j r) * x r)) =
        ∑ r : Fin n, ι (MvPolynomial.pderiv l (qk i j r)) * x r := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hdt_leib l, hdt_ι l, hdt_x l r, mul_zero, add_zero]
    rw [hdt_xx, map_add, map_add, hdt_leib l, hdt_ι l, hdt_xij, mul_zero, add_zero, hdt_ι l,
      hdt_sum] at hd
    exact mvPoly_mul_var_deg2_eq h hij _ _ _ hd.symm
  have hc_C : ∀ (i j : Fin n), ∃ c₀ : k, i < j → c i j = MvPolynomial.C c₀ := fun i j ↦ by
    by_cases hij : i < j
    · obtain ⟨c₀, hc₀⟩ := mv2_eq_C_of_pderiv_eq_zero (c i j) (fun l ↦ (hrel_xx i j hij l).1)
      exact ⟨c₀, fun _ ↦ hc₀⟩
    · exact ⟨1, fun h0 ↦ absurd h0 hij⟩
  have hq0_C : ∀ (i j : Fin n), ∃ q₀ : k, i < j → q0 i j = MvPolynomial.C q₀ := fun i j ↦ by
    by_cases hij : i < j
    · obtain ⟨q₀, hq₀⟩ :=
        mv2_eq_C_of_pderiv_eq_zero (q0 i j) (fun l ↦ (hrel_xx i j hij l).2.1)
      exact ⟨q₀, fun _ ↦ hq₀⟩
    · exact ⟨0, fun h0 ↦ absurd h0 hij⟩
  have hqk_C : ∀ (i j r : Fin n), ∃ q₀ : k, i < j → qk i j r = MvPolynomial.C q₀ := fun i j r ↦ by
    by_cases hij : i < j
    · obtain ⟨q₀, hq₀⟩ :=
        mv2_eq_C_of_pderiv_eq_zero (qk i j r) (fun l ↦ (hrel_xx i j hij l).2.2 r)
      exact ⟨q₀, fun _ ↦ hq₀⟩
    · exact ⟨0, fun h0 ↦ absurd h0 hij⟩
  choose c0 hc0 using hc_C
  choose q0' hq0' using hq0_C
  choose qk' hqk' using hqk_C
  let c' : Fin n → Fin n → kˣ := fun i j ↦
    if hij : i < j then Units.mk0 (c0 i j) (fun h0 ↦ hc_ne i j hij (by rw [hc0 i j hij, h0]; simp))
    else 1
  have hc'_eq : ∀ i j : Fin n, i < j → c i j = MvPolynomial.C (c' i j : k) := fun i j hij ↦ by
    dsimp only [c']
    simp only [hij, ↓reduceDIte, Units.val_mk0, hc0 i j hij]
  have ha_ne : ∀ (i : Fin n) (j : Fin 2), a i j j ≠ 0 := fun i j ha0 ↦ by
    have hσ_eq : h.sigmaAlgHom i (MvPolynomial.X j) = h.sigmaAlgHom i (MvPolynomial.C (b i j)) := by
      rw [hsσ i j, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
      fin_cases j
      · dsimp at ha0 ⊢; rw [h_off i 0 1 (by decide), ha0]; simp
      · dsimp at ha0 ⊢; rw [h_off i 1 0 (by decide), ha0]; simp
    have hXC := hσ_inj i hσ_eq
    have hc := congrArg (fun q : MvPolynomial (Fin 2) k ↦ q.coeff (Finsupp.single j 1)) hXC
    have hne : (Finsupp.single j 1 : Fin 2 →₀ ℕ) ≠ 0 := fun h0 ↦ by
      have hj := congrArg (fun f : Fin 2 →₀ ℕ ↦ f j) h0; simp at hj
    simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne.symm] at hc
  let a' : Fin n → Fin 2 → kˣ := fun i j ↦ Units.mk0 (a i j j) (ha_ne i j)
  have ha'_eq : ∀ (i : Fin n) (j : Fin 2), (a' i j : k) = a i j j := fun _ _ ↦ rfl
  have hCi : ∀ t : k, ι (MvPolynomial.C t) = algebraMap k A t := fun t ↦ by
    rw [← MvPolynomial.algebraMap_eq, ι.commutes]
  have hred : IsTwoVarSkewPBW h a' b p' c' q0' qk' := by
    rw [isTwoVarSkewPBW_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hsσ i j]
      fin_cases j
      · dsimp; rw [h_off i 0 1 (by decide)]; simp [ha'_eq]
      · dsimp; rw [h_off i 1 0 (by decide)]; simp [ha'_eq]
    · rw [hsδ i j, hp' i]
    · rw [hsxx i j hij, hc'_eq i j hij, hq0' i j hij]
      simp_rw [hqk' i j _ hij, hCi, Algebra.smul_def]
  exact ⟨h_off, a', p', c', q0', qk', ha'_eq, hp', hc'_eq, hq0', hqk', hred⟩

end LeibnizReduction

section GeneralTwoVar

/-- Necessary and sufficient conditions for `ν_{t_l}` (`l : Fin 2`, `ι f ↦ ι f`,
`x_i ↦ a_{ill} x_i`) to extend to algebra automorphisms of `IsTwoVarSkewPBW`. -/
def TwoVarNuTConds {k : Type*} [CommRing k] {n : ℕ} (a : Fin n → Fin 2 → kˣ) (p : Fin n → k)
    (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) : Prop :=
  (∀ (l : Fin 2) (i : Fin n), ((a i l : k) - 1) * p i = 0) ∧
  ∀ (l : Fin 2) (i j : Fin n), i < j →
    ((a i l : k) * (a j l : k) - 1) * q0 i j = 0 ∧
    ∀ r : Fin n, ((a i l : k) * (a j l : k) - (a r l : k)) * qk i j r = 0

theorem twoVarNuTConds_def {k : Type*} [CommRing k] {n : ℕ} (a : Fin n → Fin 2 → kˣ)
    (p : Fin n → k) (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) :
    TwoVarNuTConds a p q0 qk =
      ((∀ (l : Fin 2) (i : Fin n), ((a i l : k) - 1) * p i = 0) ∧
       ∀ (l : Fin 2) (i j : Fin n), i < j →
         ((a i l : k) * (a j l : k) - 1) * q0 i j = 0 ∧
         ∀ r : Fin n, ((a i l : k) * (a j l : k) - (a r l : k)) * qk i j r = 0) := by
  rfl

theorem twoVarNuTConds_iff {k : Type*} [CommRing k] {n : ℕ} (a : Fin n → Fin 2 → kˣ)
    (p : Fin n → k) (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) :
    TwoVarNuTConds a p q0 qk ↔
      (∀ (l : Fin 2) (i : Fin n), ((a i l : k) - 1) * p i = 0) ∧
      ∀ (l : Fin 2) (i j : Fin n), i < j →
        ((a i l : k) * (a j l : k) - 1) * q0 i j = 0 ∧
        ∀ r : Fin n, ((a i l : k) * (a j l : k) - (a r l : k)) * qk i j r = 0 := by
  exact Iff.rfl

/-- Necessary and sufficient conditions for `ν_{x_s}` (`s : Fin n`) to simultaneously extend to
algebra automorphisms of `IsTwoVarSkewPBW`. -/
def TwoVarNuXConds {k : Type*} [Field k] {n : ℕ} (a : Fin n → Fin 2 → kˣ)
    (b : Fin n → Fin 2 → k) (p : Fin n → k) (c : Fin n → Fin n → kˣ)
    (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) : Prop :=
  (∀ (l : Fin 2) (s i : Fin n), s ≠ i → b s l * ((a i l : k) - 1) = b i l * ((a s l : k) - 1)) ∧
  (∀ (l : Fin 2) (s i : Fin n), s ≠ i → spbwVarW c qk s i * ((a i l : k) - 1) = 0) ∧
  (∀ (l : Fin 2) (s i : Fin n), s ≠ i →
    p i * ((spbwVarU c s i : k) * ((a s l)⁻¹ : kˣ) - 1) = b i l * spbwVarW c qk s i) ∧
  (∀ (l : Fin 2) (s : Fin n), p s * (((a s l)⁻¹ : kˣ) - 1) = 0) ∧
  SkewPBWVarAutoConds c q0 qk

theorem twoVarNuXConds_def {k : Type*} [Field k] {n : ℕ} (a : Fin n → Fin 2 → kˣ)
    (b : Fin n → Fin 2 → k) (p : Fin n → k) (c : Fin n → Fin n → kˣ)
    (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) :
    TwoVarNuXConds a b p c q0 qk =
      ((∀ (l : Fin 2) (s i : Fin n), s ≠ i →
          b s l * ((a i l : k) - 1) = b i l * ((a s l : k) - 1)) ∧
       (∀ (l : Fin 2) (s i : Fin n), s ≠ i → spbwVarW c qk s i * ((a i l : k) - 1) = 0) ∧
       (∀ (l : Fin 2) (s i : Fin n), s ≠ i →
         p i * ((spbwVarU c s i : k) * ((a s l)⁻¹ : kˣ) - 1) = b i l * spbwVarW c qk s i) ∧
       (∀ (l : Fin 2) (s : Fin n), p s * (((a s l)⁻¹ : kˣ) - 1) = 0) ∧
       SkewPBWVarAutoConds c q0 qk) := by
  rfl

theorem twoVarNuXConds_iff {k : Type*} [Field k] {n : ℕ} (a : Fin n → Fin 2 → kˣ)
    (b : Fin n → Fin 2 → k) (p : Fin n → k) (c : Fin n → Fin n → kˣ)
    (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) :
    TwoVarNuXConds a b p c q0 qk ↔
      (∀ (l : Fin 2) (s i : Fin n), s ≠ i →
        b s l * ((a i l : k) - 1) = b i l * ((a s l : k) - 1)) ∧
      (∀ (l : Fin 2) (s i : Fin n), s ≠ i → spbwVarW c qk s i * ((a i l : k) - 1) = 0) ∧
      (∀ (l : Fin 2) (s i : Fin n), s ≠ i →
        p i * ((spbwVarU c s i : k) * ((a s l)⁻¹ : kˣ) - 1) = b i l * spbwVarW c qk s i) ∧
      (∀ (l : Fin 2) (s : Fin n), p s * (((a s l)⁻¹ : kˣ) - 1) = 0) ∧
      SkewPBWVarAutoConds c q0 qk := by
  exact Iff.rfl

/-- Under `(4.56)` and `(4.57)`, the exact `ν_{x_s}` scalar condition is algebraically equivalent
to `(4.58)` (`p_i (u_{s,i} - a_{sll}) = b_{il} w_{s,i}`). -/
theorem twoVar_458_iff {k : Type*} [Field k] {n : ℕ} (a : Fin n → Fin 2 → kˣ)
    (b : Fin n → Fin 2 → k) (p : Fin n → k) (c : Fin n → Fin n → kˣ)
    (qk : Fin n → Fin n → Fin n → k)
    (h56 : ∀ (l : Fin 2) (s i : Fin n), s ≠ i →
      b s l * ((a i l : k) - 1) = b i l * ((a s l : k) - 1))
    (h57 : ∀ (l : Fin 2) (s i : Fin n), s ≠ i → spbwVarW c qk s i * ((a i l : k) - 1) = 0)
    (l : Fin 2) {s i : Fin n} (hsi : s ≠ i) :
    (p i * ((spbwVarU c s i : k) * ((a s l)⁻¹ : kˣ) - 1) = b i l * spbwVarW c qk s i) ↔
      (p i * ((spbwVarU c s i : k) - (a s l : k)) = b i l * spbwVarW c qk s i) := by
  have hw0 : ((a s l : k) - 1) * (b i l * spbwVarW c qk s i) = 0 := by
    calc ((a s l : k) - 1) * (b i l * spbwVarW c qk s i)
        = spbwVarW c qk s i * (b i l * ((a s l : k) - 1)) := by ring
      _ = spbwVarW c qk s i * (b s l * ((a i l : k) - 1)) := by rw [h56 l s i hsi]
      _ = b s l * (spbwVarW c qk s i * ((a i l : k) - 1)) := by ring
      _ = 0 := by rw [h57 l s i hsi, mul_zero]
  have haw : (a s l : k) * (b i l * spbwVarW c qk s i) = b i l * spbwVarW c qk s i := by
    linear_combination hw0
  have has : (a s l : k) * ((a s l)⁻¹ : kˣ) = 1 := by simp
  constructor <;> intro h
  · have hmul := congrArg (fun t : k ↦ (a s l : k) * t) h
    rw [haw] at hmul
    calc p i * ((spbwVarU c s i : k) - (a s l : k))
        = p i * ((spbwVarU c s i : k) * ((a s l : k) * ((a s l)⁻¹ : kˣ)) - (a s l : k)) := by
            rw [has, mul_one]
      _ = (a s l : k) * (p i * ((spbwVarU c s i : k) * ((a s l)⁻¹ : kˣ) - 1)) := by ring
      _ = b i l * spbwVarW c qk s i := hmul
  · have hmul : (a s l : k) * (p i * ((spbwVarU c s i : k) * ((a s l)⁻¹ : kˣ) - 1)) =
        (a s l : k) * (b i l * spbwVarW c qk s i) := by
      calc (a s l : k) * (p i * ((spbwVarU c s i : k) * ((a s l)⁻¹ : kˣ) - 1))
          = p i * ((spbwVarU c s i : k) * ((a s l : k) * ((a s l)⁻¹ : kˣ)) - (a s l : k)) := by
              ring
        _ = p i * ((spbwVarU c s i : k) - (a s l : k)) := by rw [has, mul_one]
        _ = b i l * spbwVarW c qk s i := h
        _ = (a s l : k) * (b i l * spbwVarW c qk s i) := haw.symm
    exact mul_left_cancel₀ (a s l).ne_zero hmul

private lemma twoVar_nuT_x_mul_X {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → Fin 2 → kˣ} {b : Fin n → Fin 2 → k}
    {p : Fin n → k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (l : Fin 2) (i : Fin n) (j : Fin 2) :
    ((a i l : k) • x i) * ι (MvPolynomial.X j) -
      ((a i j : k) • (ι (MvPolynomial.X j) * ((a i l : k) • x i)) +
        b i j • ((a i l : k) • x i) + algebraMap k A (p i)) =
      algebraMap k A (((a i l : k) - 1) * p i) := by
  rw [smul_mul_assoc, hs.x_mul_X i j, smul_add, smul_add, smul_smul, smul_smul,
    Algebra.smul_def (a i l : k) (algebraMap k A (p i)), ← map_mul,
    mul_smul_comm (a i l : k) (ι (MvPolynomial.X j)) (x i),
    smul_smul, smul_smul, mul_comm (a i j : k) (a i l : k), mul_comm (b i j) (a i l : k)]
  have hsplit : ∀ (X₀ Y₀ Z₁ Z₂ : A), (X₀ + Y₀ + Z₁) - (X₀ + Y₀ + Z₂) = Z₁ - Z₂ := fun _ _ _ _ ↦ by
    abel
  rw [hsplit, ← map_sub, sub_mul, one_mul]

private lemma twoVar_nuT_hxx_diff {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → Fin 2 → kˣ} {b : Fin n → Fin 2 → k}
    {p : Fin n → k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (l : Fin 2) {i j : Fin n} (hij : i < j) :
    let yx : Fin n → A := fun r ↦ (a r l : k) • x r
    yx j * yx i -
      ((c i j : k) • (yx i * yx j) + algebraMap k A (q0 i j) + ∑ r : Fin n, qk i j r • yx r) =
      algebraMap k A (((a i l : k) * (a j l : k) - 1) * q0 i j) +
        ∑ r : Fin n,
          algebraMap k A (((a i l : k) * (a j l : k) - (a r l : k)) * qk i j r) * x r := by
  intro yx
  dsimp only [yx]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hs.mul_var_lt hij, smul_add, smul_add, smul_smul,
    Algebra.smul_def _ (algebraMap k A (q0 i j)), ← map_mul, Finset.smul_sum, smul_mul_assoc,
    mul_smul_comm, smul_smul, smul_smul]
  have h1 : (a j l : k) * (a i l : k) * (c i j : k) = (c i j : k) * (a i l : k) * (a j l : k) :=
    by ring
  have h2 : algebraMap k A ((a j l : k) * (a i l : k) * q0 i j) - algebraMap k A (q0 i j) =
      algebraMap k A (((a i l : k) * (a j l : k) - 1) * q0 i j) := by
    rw [← map_sub]; congr 1; ring
  have h3 : (∑ r : Fin n, ((a j l : k) * (a i l : k)) • qk i j r • x r) -
      ∑ r : Fin n, qk i j r • (a r l : k) • x r =
      ∑ r : Fin n, algebraMap k A (((a i l : k) * (a j l : k) - (a r l : k)) * qk i j r) * x r := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_smul, smul_smul, ← sub_smul, Algebra.smul_def]
    congr 2; ring
  rw [h1]
  have hsplit : ∀ (X₀ Y₀ Y₁ Z₀ Z₁ : A), (X₀ + Y₀ + Y₁) - (X₀ + Z₀ + Z₁) = (Y₀ - Z₀) + (Y₁ - Z₁) :=
    fun _ _ _ _ _ ↦ by abel
  rw [hsplit, h2, h3]

/-- Equivalence between extending `ν_{t_l}` (`l : Fin 2`, `ι f ↦ ι f`, `x_i ↦ a_{ill} x_i`)
to algebra automorphisms and `TwoVarNuTConds`. -/
theorem twoVar_nuT_extends_iff {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → Fin 2 → kˣ} {b : Fin n → Fin 2 → k}
    {p : Fin n → k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsTwoVarSkewPBW h a b p c q0 qk) :
    (∀ l : Fin 2, ∃ νt : A ≃ₐ[k] A,
        (∀ f : MvPolynomial (Fin 2) k, νt (ι f) = ι f) ∧
        ∀ i : Fin n, νt (x i) = (a i l : k) • x i) ↔
      TwoVarNuTConds a p q0 qk := by
  rw [twoVarNuTConds_iff]
  constructor
  · intro hν
    choose νt hνC hνx using hν
    refine ⟨fun l i ↦ ?_, fun l i j hij ↦ ?_⟩
    · have hrel := congrArg (νt l) (hs.x_mul_X i l)
      simp only [map_add, map_mul, map_smul, AlgEquiv.commutes, hνC, hνx] at hrel
      have hd := sub_eq_zero.mpr hrel
      rw [twoVar_nuT_x_mul_X hs l i l] at hd
      exact algebraMap_injective_of_spbw h (by simpa using hd)
    · have hrel := congrArg (νt l) (hs.mul_var_lt hij)
      simp only [map_add, map_mul, map_smul, AlgEquiv.commutes, map_sum, hνx] at hrel
      have hd := sub_eq_zero.mpr hrel
      rw [twoVar_nuT_hxx_diff hs l hij, algebraMap_mul_var_eq_tv h] at hd
      exact hd
  · rintro ⟨hp, hqq⟩ l
    let yt : Fin 2 → A := fun j ↦ ι (MvPolynomial.X j)
    let yx : Fin n → A := fun i ↦ (a i l : k) • x i
    have htt : yt 0 * yt 1 = yt 1 * yt 0 := by
      simp only [yt, ← map_mul, mul_comm (MvPolynomial.X (0 : Fin 2))]
    have hxt : ∀ (i : Fin n) (j : Fin 2),
        yx i * yt j = (a i j : k) • (yt j * yx i) + b i j • yx i + algebraMap k A (p i) := by
      intro i j
      have hd : yx i * yt j -
          ((a i j : k) • (yt j * yx i) + b i j • yx i + algebraMap k A (p i)) = 0 := by
        dsimp only [yt, yx]
        rw [twoVar_nuT_x_mul_X hs l i j, hp l i, map_zero]
      exact sub_eq_zero.mp hd
    have hxx : ∀ i j : Fin n, i < j →
        yx j * yx i = (c i j : k) • (yx i * yx j) + algebraMap k A (q0 i j) +
          ∑ r : Fin n, qk i j r • yx r := by
      intro i j hij
      have hd : yx j * yx i -
          ((c i j : k) • (yx i * yx j) + algebraMap k A (q0 i j) +
            ∑ r : Fin n, qk i j r • yx r) = 0 := by
        dsimp only [yx]
        rw [twoVar_nuT_hxx_diff hs l hij, (hqq l i j hij).1, map_zero, zero_add]
        exact Finset.sum_eq_zero fun r _ ↦ by rw [(hqq l i j hij).2 r, map_zero, zero_mul]
      exact sub_eq_zero.mp hd
    let φ : A →ₐ[k] A := twoVarLiftAlgHom hs yt htt yx hxt hxx
    have hφ_ι : ∀ f : MvPolynomial (Fin 2) k, φ (ι f) =
        ι ((AlgEquiv.refl : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k) f) := fun f ↦ by
      have hcomp : φ.comp ι = ι := MvPolynomial.algHom_ext fun j ↦ by simp [φ, yt]
      exact AlgHom.congr_fun hcomp f
    let νt : A ≃ₐ[k] A := spbw_affineTriangular_algEquiv h φ
      (AlgEquiv.refl : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k) (fun i ↦ a i l) 0
      hφ_ι (fun i ↦ by simp [φ, yx])
    refine ⟨νt, fun f ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [νt]; rw [spbw_affineTriangular_algEquiv_apply, hφ_ι]; rfl
    · dsimp only [νt]; rw [spbw_affineTriangular_algEquiv_apply]; simp [φ, yx]

private lemma twoVar_nuX_x_mul_X {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → Fin 2 → kˣ} {b : Fin n → Fin 2 → k}
    {p : Fin n → k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (s r : Fin n) (l : Fin 2) :
    let eR := (mv2DiagAffineEquiv (a s 0) (b s 0) (a s 1) (b s 1)).symm
    let u := (spbwVarU c s r : k)
    let w := spbwVarW c qk s r
    let y := u • x r + algebraMap k A w
    y * ι (eR (MvPolynomial.X l)) -
      ((a r l : k) • (ι (eR (MvPolynomial.X l)) * y) + b r l • y + algebraMap k A (p r)) =
      ι (MvPolynomial.C
          (u * ((a s l)⁻¹ : kˣ) * (b s l * ((a r l : k) - 1) - b r l * ((a s l : k) - 1)))) *
          x r +
        ι (-(MvPolynomial.C (w * ((a r l : k) - 1) * ((a s l)⁻¹ : kˣ)) * MvPolynomial.X l) +
          MvPolynomial.C (u * ((a s l)⁻¹ : kˣ) * p r - p r +
            w * ((a s l)⁻¹ : kˣ) * ((a r l : k) - 1) * b s l - b r l * w)) := by
  intro eR u w y
  have hCi : ∀ t : k, algebraMap k A t = ι (MvPolynomial.C t) := fun t ↦ by
    rw [← MvPolynomial.algebraMap_eq, ι.commutes]
  have hsm : ∀ (t : k) (z : A), t • z = ι (MvPolynomial.C t) * z := fun t z ↦ by
    rw [Algebra.smul_def, hCi]
  have heX : eR (MvPolynomial.X l) =
      MvPolynomial.C (((a s l)⁻¹ : kˣ) : k) * (MvPolynomial.X l - MvPolynomial.C (b s l)) := by
    fin_cases l <;>
      [exact mv2DiagAffineEquiv_symm_X_zero ..; exact mv2DiagAffineEquiv_symm_X_one ..]
  have h_comm : ∀ t : k, x r * ι (MvPolynomial.C t) = ι (MvPolynomial.C t) * x r := fun t ↦ by
    rw [← hCi t, Algebra.commutes]
  have hxe : x r * ι (eR (MvPolynomial.X l)) =
      ι (MvPolynomial.C (((a s l)⁻¹ : kˣ) : k) *
          (MvPolynomial.C (a r l : k) * MvPolynomial.X l + MvPolynomial.C (b r l) -
            MvPolynomial.C (b s l))) * x r +
        ι (MvPolynomial.C ((((a s l)⁻¹ : kˣ) : k) * p r)) := by
    have hx : x r * ι (MvPolynomial.X l) =
        ι (MvPolynomial.C (a r l : k) * MvPolynomial.X l + MvPolynomial.C (b r l)) * x r +
          ι (MvPolynomial.C (p r)) := by
      rw [hs.x_mul_X r l, Algebra.smul_def, Algebra.smul_def, hCi, hCi, hCi, map_add, map_mul,
        ← mul_assoc, add_mul]
    calc x r * ι (eR (MvPolynomial.X l))
        = x r * (ι (MvPolynomial.C (((a s l)⁻¹ : kˣ) : k)) *
            (ι (MvPolynomial.X l) - ι (MvPolynomial.C (b s l)))) := by rw [heX, map_mul, map_sub]
      _ = ι (MvPolynomial.C (((a s l)⁻¹ : kˣ) : k)) *
            (x r * ι (MvPolynomial.X l) - x r * ι (MvPolynomial.C (b s l))) := by
          rw [← mul_assoc, h_comm, mul_assoc, mul_sub]
      _ = ι (MvPolynomial.C (((a s l)⁻¹ : kˣ) : k)) *
            (ι (MvPolynomial.C (a r l : k) * MvPolynomial.X l + MvPolynomial.C (b r l)) * x r +
              ι (MvPolynomial.C (p r)) - ι (MvPolynomial.C (b s l)) * x r) := by
          rw [hx, h_comm]
      _ = _ := by
          simp only [mul_sub, mul_add, ← mul_assoc, ← map_mul]
          rw [add_sub_right_comm, ← sub_mul, ← map_sub]
  have hLHS : y * ι (eR (MvPolynomial.X l)) =
      ι (MvPolynomial.C (u * (((a s l)⁻¹ : kˣ) : k)) *
          (MvPolynomial.C (a r l : k) * MvPolynomial.X l + MvPolynomial.C (b r l) -
            MvPolynomial.C (b s l))) * x r +
        ι (MvPolynomial.C (u * (((a s l)⁻¹ : kˣ) : k) * p r) +
          MvPolynomial.C w * eR (MvPolynomial.X l)) := by
    dsimp only [y]
    rw [add_mul, smul_mul_assoc, hxe, smul_add]
    simp only [hsm, hCi w, ← mul_assoc, ← map_mul, add_assoc, ← map_add]
  have hRHS : (a r l : k) • (ι (eR (MvPolynomial.X l)) * y) + b r l • y + algebraMap k A (p r) =
      ι (MvPolynomial.C ((a r l : k) * u) * eR (MvPolynomial.X l) + MvPolynomial.C (b r l * u)) *
          x r +
        ι (MvPolynomial.C ((a r l : k) * w) * eR (MvPolynomial.X l) + MvPolynomial.C (b r l * w) +
          MvPolynomial.C (p r)) := by
    dsimp only [y]
    have hm1 : (a r l : k) • (ι (eR (MvPolynomial.X l)) * (u • x r)) =
        ι (MvPolynomial.C ((a r l : k) * u) * eR (MvPolynomial.X l)) * x r := by
      rw [mul_smul_comm, smul_smul, hsm, ← mul_assoc, ← map_mul]
    have hm2 : (a r l : k) • (ι (eR (MvPolynomial.X l)) * algebraMap k A w) =
        ι (MvPolynomial.C ((a r l : k) * w) * eR (MvPolynomial.X l)) := by
      rw [hCi w, ← map_mul, hsm, ← map_mul]
      congr 1; simp only [map_mul]; ring
    have hm3 : b r l • (u • x r) = ι (MvPolynomial.C (b r l * u)) * x r := by
      rw [smul_smul, hsm]
    have hm4 : b r l • algebraMap k A w = ι (MvPolynomial.C (b r l * w)) := by
      rw [hCi w, hsm, ← map_mul]; congr 1; simp only [map_mul]
    rw [mul_add, smul_add, smul_add, hm1, hm2, hm3, hm4, hCi (p r), add_assoc, add_assoc,
      add_assoc]
    have hcomm : ι (MvPolynomial.C ((a r l : k) * w) * eR (MvPolynomial.X l)) +
        (ι (MvPolynomial.C (b r l * u)) * x r +
          (ι (MvPolynomial.C (b r l * w)) + ι (MvPolynomial.C (p r)))) =
        ι (MvPolynomial.C (b r l * u)) * x r +
          (ι (MvPolynomial.C ((a r l : k) * w) * eR (MvPolynomial.X l)) +
            (ι (MvPolynomial.C (b r l * w)) + ι (MvPolynomial.C (p r)))) := by abel
    rw [hcomm, ← add_assoc (ι (MvPolynomial.C ((a r l : k) * u) * eR (MvPolynomial.X l)) * x r),
      ← add_mul, ← map_add, ← map_add, ← map_add, ← add_assoc]
  have hCa : (MvPolynomial.C (((a s l)⁻¹ : kˣ) : k) * MvPolynomial.C (a s l : k) :
      MvPolynomial (Fin 2) k) = 1 := by
    rw [← map_mul, show (((a s l)⁻¹ : kˣ) : k) * (a s l : k) = 1 by simp, map_one]
  have hc1 : MvPolynomial.C (u * (((a s l)⁻¹ : kˣ) : k)) *
        (MvPolynomial.C (a r l : k) * MvPolynomial.X l + MvPolynomial.C (b r l) -
          MvPolynomial.C (b s l)) -
      (MvPolynomial.C ((a r l : k) * u) * eR (MvPolynomial.X l) + MvPolynomial.C (b r l * u)) =
      MvPolynomial.C
        (u * (((a s l)⁻¹ : kˣ) : k) * (b s l * ((a r l : k) - 1) - b r l * ((a s l : k) - 1))) := by
    rw [heX]
    simp only [map_mul, map_sub, map_one]
    linear_combination (MvPolynomial.C u * MvPolynomial.C (b r l)) * hCa
  have hc0 : (MvPolynomial.C (u * (((a s l)⁻¹ : kˣ) : k) * p r) +
        MvPolynomial.C w * eR (MvPolynomial.X l)) -
      (MvPolynomial.C ((a r l : k) * w) * eR (MvPolynomial.X l) + MvPolynomial.C (b r l * w) +
        MvPolynomial.C (p r)) =
      -(MvPolynomial.C (w * ((a r l : k) - 1) * (((a s l)⁻¹ : kˣ) : k)) * MvPolynomial.X l) +
        MvPolynomial.C (u * (((a s l)⁻¹ : kˣ) : k) * p r - p r +
          w * (((a s l)⁻¹ : kˣ) : k) * ((a r l : k) - 1) * b s l - b r l * w) := by
    rw [heX]
    simp only [map_mul, map_sub, map_add, map_one]
    ring
  have hsub_eq : ∀ (P Q R S : MvPolynomial (Fin 2) k),
      (ι P * x r + ι Q) - (ι R * x r + ι S) = ι (P - R) * x r + ι (Q - S) := fun P Q R S ↦ by
    simp only [map_sub, sub_mul]; abel
  rw [hLHS, hRHS, hsub_eq, hc1, hc0]

/-- Equivalence between simultaneously extending `ν_{x_s}` (`s : Fin n`) to algebra automorphisms
and `TwoVarNuXConds`. -/
theorem twoVar_nuX_extends_iff {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → Fin 2 → kˣ} {b : Fin n → Fin 2 → k}
    {p : Fin n → k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsTwoVarSkewPBW h a b p c q0 qk) :
    (∀ s : Fin n, ∃ νx : A ≃ₐ[k] A,
        (∀ f : MvPolynomial (Fin 2) k,
          νx (ι f) = ι ((mv2DiagAffineEquiv (a s 0) (b s 0) (a s 1) (b s 1)).symm f)) ∧
        νx (x s) = x s ∧
        (∀ j : Fin n, s < j → νx (x j) = (c s j : k) • x j + algebraMap k A (qk s j s)) ∧
        (∀ i : Fin n, i < s →
          νx (x i) = ((c i s)⁻¹ : kˣ) • x i +
            algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s))) ↔
      TwoVarNuXConds a b p c q0 qk := by
  rw [twoVarNuXConds_iff]
  let yx : Fin n → Fin n → A := fun s r ↦
    (spbwVarU c s r : k) • x r + algebraMap k A (spbwVarW c qk s r)
  have hyx_self : ∀ s : Fin n, yx s s = x s := fun s ↦ by simp [yx]
  have hyx_lt : ∀ {s j : Fin n}, s < j →
      yx s j = (c s j : k) • x j + algebraMap k A (qk s j s) := fun hsj ↦ by
    simp [yx, spbwVarU_of_lt hsj, spbwVarW_of_lt hsj]
  have hyx_gt : ∀ {s i : Fin n}, i < s →
      yx s i = ((c i s)⁻¹ : kˣ) • x i + algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s) :=
    fun his ↦ by simp [yx, spbwVarU_of_gt his, spbwVarW_of_gt his, Units.smul_def]
  constructor
  · intro hν
    choose νx hνC hνs hνlt hνgt using hν
    have hνyx : ∀ s r : Fin n, νx s (x r) = yx s r := fun s r ↦ by
      rcases lt_trichotomy r s with hrs | rfl | hsr
      · rw [hνgt s r hrs, hyx_gt hrs]
      · rw [hνs r, hyx_self r]
      · rw [hνlt s r hsr, hyx_lt hsr]
    have hxt_rel : ∀ (l : Fin 2) (s r : Fin n),
        (spbwVarU c s r : k) * ((a s l)⁻¹ : kˣ) *
            (b s l * ((a r l : k) - 1) - b r l * ((a s l : k) - 1)) = 0 ∧
          spbwVarW c qk s r * ((a r l : k) - 1) * ((a s l)⁻¹ : kˣ) = 0 ∧
          (spbwVarU c s r : k) * ((a s l)⁻¹ : kˣ) * p r - p r +
            spbwVarW c qk s r * ((a s l)⁻¹ : kˣ) * ((a r l : k) - 1) * b s l -
            b r l * spbwVarW c qk s r = 0 := fun l s r ↦ by
      have hrel := congrArg (νx s) (hs.x_mul_X r l)
      simp only [map_add, map_mul, map_smul, AlgEquiv.commutes, hνC, hνyx] at hrel
      have hd := sub_eq_zero.mpr hrel
      rw [twoVar_nuX_x_mul_X hs s r l] at hd
      let f0 : MvPolynomial (Fin 2) k :=
        -(MvPolynomial.C (spbwVarW c qk s r * ((a r l : k) - 1) * ((a s l)⁻¹ : kˣ)) *
            MvPolynomial.X l) +
          MvPolynomial.C ((spbwVarU c s r : k) * ((a s l)⁻¹ : kˣ) * p r - p r +
            spbwVarW c qk s r * ((a s l)⁻¹ : kˣ) * ((a r l : k) - 1) * b s l -
            b r l * spbwVarW c qk s r)
      let f1 : Fin n → MvPolynomial (Fin 2) k := fun m ↦
        if m = r then MvPolynomial.C ((spbwVarU c s r : k) * ((a s l)⁻¹ : kˣ) *
          (b s l * ((a r l : k) - 1) - b r l * ((a s l : k) - 1))) else 0
      have hsum : ι f0 + ∑ m : Fin n, ι (f1 m) * x m = 0 := by
        rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r) (fun m _ hmr ↦ by simp [f1, hmr])]
        simp only [f1, ↓reduceIte]
        rw [add_comm (ι f0)]
        exact hd
      obtain ⟨hf0, hf1⟩ := (mvPoly_mul_var_eq h f0 f1).mp hsum
      have hfr := hf1 r
      simp only [f1, ↓reduceIte, MvPolynomial.C_eq_zero] at hfr
      have hne : (Finsupp.single l 1 : Fin 2 →₀ ℕ) ≠ 0 := fun h0 ↦ by
        have hl := congrArg (fun f : Fin 2 →₀ ℕ ↦ f l) h0; simp at hl
      have hc1 := congrArg (fun q : MvPolynomial (Fin 2) k ↦ q.coeff (Finsupp.single l 1)) hf0
      have hc0 := congrArg (fun q : MvPolynomial (Fin 2) k ↦ q.coeff 0) hf0
      have hadd : ∀ (p q : MvPolynomial (Fin 2) k) (m : Fin 2 →₀ ℕ),
          (p + q).coeff m = p.coeff m + q.coeff m := fun _ _ _ ↦ rfl
      have hneg : ∀ (q : MvPolynomial (Fin 2) k) (m : Fin 2 →₀ ℕ), (-q).coeff m = -q.coeff m :=
        fun _ _ ↦ rfl
      have hzero : ∀ (m : Fin 2 →₀ ℕ), (0 : MvPolynomial (Fin 2) k).coeff m = 0 := fun _ ↦ rfl
      simp only [f0, hadd, hneg, hzero, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ↓reduceIte,
        mul_one, MvPolynomial.coeff_C, hne.symm, add_zero, neg_eq_zero] at hc1
      simp only [f0, hadd, hneg, hzero, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne,
        ↓reduceIte, mul_zero, neg_zero, zero_add, MvPolynomial.coeff_C] at hc0
      exact ⟨hfr, hc1, hc0⟩
    refine ⟨fun l s i hsi ↦ ?_, fun l s i hsi ↦ ?_, fun l s i hsi ↦ ?_, fun l s ↦ ?_,
        (skewPBWVarAutoConds_iff c q0 qk).mpr fun s i j hij ↦ ?_⟩
    · have h1 := (hxt_rel l s i).1
      have hnz : (spbwVarU c s i : k) * ((a s l)⁻¹ : kˣ) ≠ 0 :=
        mul_ne_zero (spbwVarU c s i).ne_zero (a s l)⁻¹.ne_zero
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hnz)
    · exact (mul_eq_zero.mp (hxt_rel l s i).2.1).resolve_right (a s l)⁻¹.ne_zero
    · have h2 := (hxt_rel l s i).2.1
      have h3 := (hxt_rel l s i).2.2
      have hw0 : spbwVarW c qk s i * ((a i l : k) - 1) = 0 :=
        (mul_eq_zero.mp h2).resolve_right (a s l)⁻¹.ne_zero
      rw [mul_comm (spbwVarW c qk s i), mul_assoc (((a s l)⁻¹ : kˣ) : k), hw0, mul_zero, zero_mul,
        add_zero] at h3
      linear_combination h3
    · have h3 := (hxt_rel l s s).2.2
      simp only [spbwVarU_self, Units.val_one, one_mul, spbwVarW_self, zero_mul, add_zero,
        sub_zero, mul_zero] at h3
      linear_combination h3
    · have hrel := congrArg (νx s) (hs.mul_var_lt hij)
      simp only [map_add, map_mul, map_smul, AlgEquiv.commutes, map_sum, hνyx] at hrel
      exact (skewPBWVarAuto_hxx_iff h c q0 qk (fun i j hij ↦ hs.mul_var_lt hij) s i j hij).mp hrel
  · rintro ⟨hbr, hw, hp, hps, hvar⟩ s
    let eR := (mv2DiagAffineEquiv (a s 0) (b s 0) (a s 1) (b s 1)).symm
    let yt : Fin 2 → A := fun l ↦ ι (eR (MvPolynomial.X l))
    have htt : yt 0 * yt 1 = yt 1 * yt 0 := by
      simp only [yt, ← map_mul, mul_comm (eR (MvPolynomial.X 0))]
    have hxt : ∀ (r : Fin n) (l : Fin 2),
        yx s r * yt l = (a r l : k) • (yt l * yx s r) + b r l • yx s r + algebraMap k A (p r) := by
      intro r l
      have hd : yx s r * yt l -
          ((a r l : k) • (yt l * yx s r) + b r l • yx s r + algebraMap k A (p r)) = 0 := by
        dsimp only [yx, yt]
        rw [twoVar_nuX_x_mul_X hs s r l]
        by_cases hsr : s = r
        · subst hsr
          have hps' := hps l s
          simp only [spbwVarU_self, Units.val_one, spbwVarW_self, sub_self, mul_zero,
            map_zero, zero_mul, zero_add, one_mul, add_zero, neg_zero]
          rw [show (((a s l)⁻¹ : kˣ) : k) * p s - p s = p s * (((a s l)⁻¹ : kˣ) - 1) by ring,
            hps']
          simp
        · have hbr' := hbr l s r hsr
          have hw' := hw l s r hsr
          have hp' := hp l s r hsr
          have h0 : (spbwVarU c s r : k) * ((a s l)⁻¹ : kˣ) * p r - p r +
              spbwVarW c qk s r * ((a s l)⁻¹ : kˣ) * ((a r l : k) - 1) * b s l -
              b r l * spbwVarW c qk s r = 0 := by
            rw [mul_comm (spbwVarW c qk s r), mul_assoc (((a s l)⁻¹ : kˣ) : k), hw', mul_zero,
              zero_mul, add_zero]
            linear_combination hp'
          rw [hbr', sub_self, mul_zero, MvPolynomial.C_0, map_zero, zero_mul, zero_add, hw',
            zero_mul, MvPolynomial.C_0, zero_mul, neg_zero, zero_add, h0, MvPolynomial.C_0,
            map_zero]
      exact sub_eq_zero.mp hd
    have hxx : ∀ i j : Fin n, i < j →
        yx s j * yx s i = (c i j : k) • (yx s i * yx s j) + algebraMap k A (q0 i j) +
          ∑ r : Fin n, qk i j r • yx s r := fun i j hij ↦
      (skewPBWVarAuto_hxx_iff h c q0 qk (fun i j hij ↦ hs.mul_var_lt hij) s i j hij).mpr
        ((skewPBWVarAutoConds_iff c q0 qk).mp hvar s i j hij)
    let φ : A →ₐ[k] A := twoVarLiftAlgHom hs yt htt (yx s) hxt hxx
    have hφ_ι : ∀ f : MvPolynomial (Fin 2) k, φ (ι f) = ι (eR f) := fun f ↦ by
      have hcomp : φ.comp ι = ι.comp eR.toAlgHom := MvPolynomial.algHom_ext fun l ↦ by simp [φ, yt]
      exact AlgHom.congr_fun hcomp f
    let νx : A ≃ₐ[k] A := spbw_affineTriangular_algEquiv h φ eR (spbwVarU c s)
      (fun r ↦ MvPolynomial.C (spbwVarW c qk s r)) hφ_ι (fun r ↦ by
        simp only [φ, twoVarLiftAlgHom_apply_var, yx, ← MvPolynomial.algebraMap_eq, ι.commutes])
    refine ⟨νx, fun f ↦ ?_, ?_, fun j hsj ↦ ?_, fun i his ↦ ?_⟩
    · dsimp only [νx]; rw [spbw_affineTriangular_algEquiv_apply, hφ_ι]
    · dsimp only [νx]; rw [spbw_affineTriangular_algEquiv_apply]; simp [φ, hyx_self]
    · dsimp only [νx]; rw [spbw_affineTriangular_algEquiv_apply]; simp [φ, hyx_lt hsj]
    · dsimp only [νx]; rw [spbw_affineTriangular_algEquiv_apply]; simp [φ, hyx_gt his]

/-- Automatic commutation `ν_{t_l} ∘ ν_{t_{l'}} = ν_{t_{l'}} ∘ ν_{t_l}`. -/
theorem twoVar_nu_comm_tt {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → Fin 2 → kˣ}
    (νt : Fin 2 → (A ≃ₐ[k] A))
    (hνt_C : ∀ (l : Fin 2) (f : MvPolynomial (Fin 2) k), νt l (ι f) = ι f)
    (hνt_x : ∀ (l : Fin 2) (i : Fin n), νt l (x i) = (a i l : k) • x i) :
    ∀ l l' : Fin 2, ∀ y : A, νt l (νt l' y) = νt l' (νt l y) := fun l l' ↦ by
  have halg : (νt l).toAlgHom.comp (νt l').toAlgHom = (νt l').toAlgHom.comp (νt l).toAlgHom := by
    refine spbw_mvPoly_algHom_ext h (fun j ↦ ?_) (fun i ↦ ?_)
    · change νt l (νt l' (ι (MvPolynomial.X j))) = νt l' (νt l (ι (MvPolynomial.X j)))
      simp only [hνt_C]
    · change νt l (νt l' (x i)) = νt l' (νt l (x i))
      simp only [hνt_x, map_smul, smul_smul, mul_comm]
  exact fun y ↦ AlgHom.congr_fun halg y

/-- Automatic commutation `ν_{t_l} ∘ ν_{x_s} = ν_{x_s} ∘ ν_{t_l}` from `TwoVarNuXConds`. -/
theorem twoVar_nu_comm_tx {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → Fin 2 → kˣ} {b : Fin n → Fin 2 → k}
    {p : Fin n → k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k}
    (hX : TwoVarNuXConds a b p c q0 qk)
    (νt : Fin 2 → (A ≃ₐ[k] A))
    (hνt_C : ∀ (l : Fin 2) (f : MvPolynomial (Fin 2) k), νt l (ι f) = ι f)
    (hνt_x : ∀ (l : Fin 2) (i : Fin n), νt l (x i) = (a i l : k) • x i)
    (νx : Fin n → (A ≃ₐ[k] A))
    (hνx_C : ∀ (s : Fin n) (f : MvPolynomial (Fin 2) k),
      νx s (ι f) = ι ((mv2DiagAffineEquiv (a s 0) (b s 0) (a s 1) (b s 1)).symm f))
    (hνx_self : ∀ s : Fin n, νx s (x s) = x s)
    (hνx_lt : ∀ s j : Fin n, s < j → νx s (x j) = (c s j : k) • x j + algebraMap k A (qk s j s))
    (hνx_gt : ∀ s i : Fin n, i < s →
      νx s (x i) = ((c i s)⁻¹ : kˣ) • x i +
        algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s)) :
    ∀ (l : Fin 2) (s : Fin n) (y : A), νt l (νx s y) = νx s (νt l y) := fun l s ↦ by
  rw [twoVarNuXConds_iff] at hX
  have halg : (νt l).toAlgHom.comp (νx s).toAlgHom = (νx s).toAlgHom.comp (νt l).toAlgHom := by
    refine spbw_mvPoly_algHom_ext h (fun j ↦ ?_) (fun i ↦ ?_)
    · change νt l (νx s (ι (MvPolynomial.X j))) = νx s (νt l (ι (MvPolynomial.X j)))
      rw [hνx_C s, hνt_C l, hνt_C l, hνx_C s]
    · change νt l (νx s (x i)) = νx s (νt l (x i))
      have hνx_i : νx s (x i) =
          (spbwVarU c s i : k) • x i + algebraMap k A (spbwVarW c qk s i) := by
        rcases lt_trichotomy i s with his | rfl | hsi
        · rw [hνx_gt s i his, spbwVarU_of_gt his, spbwVarW_of_gt his, Units.smul_def]
        · rw [hνx_self i, spbwVarU_self, Units.val_one, one_smul, spbwVarW_self, map_zero,
            add_zero]
        · rw [hνx_lt s i hsi, spbwVarU_of_lt hsi, spbwVarW_of_lt hsi]
      have hw : (a i l : k) * spbwVarW c qk s i = spbwVarW c qk s i := by
        by_cases hsi : s = i
        · subst hsi; simp
        · linear_combination hX.2.1 l s i hsi
      calc νt l (νx s (x i))
          = (spbwVarU c s i : k) • ((a i l : k) • x i) + algebraMap k A (spbwVarW c qk s i) := by
            rw [hνx_i, map_add, map_smul, AlgEquiv.commutes, hνt_x l i]
        _ = (a i l : k) • ((spbwVarU c s i : k) • x i + algebraMap k A (spbwVarW c qk s i)) := by
            rw [smul_add, smul_smul, smul_smul, mul_comm (a i l : k),
              Algebra.smul_def _ (algebraMap k A _), ← map_mul, hw]
        _ = νx s (νt l (x i)) := by rw [hνt_x l i, map_smul, hνx_i]
  exact fun y ↦ AlgHom.congr_fun halg y

/-- Automatic commutation `ν_{x_r} ∘ ν_{x_s} = ν_{x_s} ∘ ν_{x_r}` from `TwoVarNuXConds`. -/
theorem twoVar_nu_comm_xx {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → Fin 2 → kˣ} {b : Fin n → Fin 2 → k}
    {p : Fin n → k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k}
    (hX : TwoVarNuXConds a b p c q0 qk)
    (νx : Fin n → (A ≃ₐ[k] A))
    (hνx_C : ∀ (s : Fin n) (f : MvPolynomial (Fin 2) k),
      νx s (ι f) = ι ((mv2DiagAffineEquiv (a s 0) (b s 0) (a s 1) (b s 1)).symm f))
    (hνx_self : ∀ s : Fin n, νx s (x s) = x s)
    (hνx_lt : ∀ s j : Fin n, s < j → νx s (x j) = (c s j : k) • x j + algebraMap k A (qk s j s))
    (hνx_gt : ∀ s i : Fin n, i < s →
      νx s (x i) = ((c i s)⁻¹ : kˣ) • x i +
        algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s)) :
    ∀ (r s : Fin n) (y : A), νx r (νx s y) = νx s (νx r y) := fun r s ↦ by
  rw [twoVarNuXConds_iff] at hX
  have halg : (νx r).toAlgHom.comp (νx s).toAlgHom = (νx s).toAlgHom.comp (νx r).toAlgHom := by
    refine spbw_mvPoly_algHom_ext h (fun l ↦ ?_) (fun i ↦ ?_)
    · change νx r (νx s (ι (MvPolynomial.X l))) = νx s (νx r (ι (MvPolynomial.X l)))
      rw [hνx_C s (MvPolynomial.X l), hνx_C r, hνx_C r (MvPolynomial.X l), hνx_C s]
      by_cases hrs : r = s
      · subst hrs; rfl
      · have hbr := hX.1 l r s hrs
        congr 1
        have har : (((a r l)⁻¹ : kˣ) : k) * (a r l : k) = 1 := by simp
        have has : (((a s l)⁻¹ : kˣ) : k) * (a s l : k) = 1 := by simp
        have hC_symm : ∀ (a0 : kˣ) (b0 : k) (a1 : kˣ) (b1 : k) (w : k),
            (mv2DiagAffineEquiv a0 b0 a1 b1).symm (MvPolynomial.C w) = MvPolynomial.C w :=
          fun a0 b0 a1 b1 w ↦ by
            rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
        have hX_symm : ∀ (t : Fin n),
            (mv2DiagAffineEquiv (a t 0) (b t 0) (a t 1) (b t 1)).symm (MvPolynomial.X l) =
              MvPolynomial.C (((a t l)⁻¹ : kˣ) : k) * (MvPolynomial.X l - MvPolynomial.C (b t l)) :=
          fun t ↦ by fin_cases l <;> [exact mv2DiagAffineEquiv_symm_X_zero ..;
            exact mv2DiagAffineEquiv_symm_X_one ..]
        simp only [hX_symm, map_mul, map_sub, hC_symm]
        have hCa_r : (MvPolynomial.C (((a r l)⁻¹ : kˣ) : k) * MvPolynomial.C (a r l : k) :
            MvPolynomial (Fin 2) k) = 1 := by
          rw [← map_mul, har, map_one]
        have hCa_s : (MvPolynomial.C (((a s l)⁻¹ : kˣ) : k) * MvPolynomial.C (a s l : k) :
            MvPolynomial (Fin 2) k) = 1 := by
          rw [← map_mul, has, map_one]
        have hCbr : (MvPolynomial.C (b r l * ((a s l : k) - 1)) : MvPolynomial (Fin 2) k) =
            MvPolynomial.C (b s l * ((a r l : k) - 1)) := congrArg MvPolynomial.C hbr
        simp only [map_mul, map_sub, map_one] at hCbr
        linear_combination
          (MvPolynomial.C (((a r l)⁻¹ : kˣ) : k) * MvPolynomial.C (((a s l)⁻¹ : kˣ) : k)) * hCbr -
            (MvPolynomial.C (((a r l)⁻¹ : kˣ) : k) * MvPolynomial.C (b r l)) * hCa_s +
            (MvPolynomial.C (((a s l)⁻¹ : kˣ) : k) * MvPolynomial.C (b s l)) * hCa_r
    · change νx r (νx s (x i)) = νx s (νx r (x i))
      have hνx : ∀ t : Fin n,
          νx t (x i) = (spbwVarU c t i : k) • x i + algebraMap k A (spbwVarW c qk t i) := fun t ↦ by
        rcases lt_trichotomy i t with hit | rfl | hti
        · rw [hνx_gt t i hit, spbwVarU_of_gt hit, spbwVarW_of_gt hit, Units.smul_def]
        · rw [hνx_self i, spbwVarU_self, Units.val_one, one_smul, spbwVarW_self, map_zero,
            add_zero]
        · rw [hνx_lt t i hti, spbwVarU_of_lt hti, spbwVarW_of_lt hti]
      have hcomm := skewPBWVarAuto_comm_var hX.2.2.2.2 r s i
      have hLHS : νx r (νx s (x i)) =
          ((spbwVarU c s i : k) * (spbwVarU c r i : k)) • x i +
            algebraMap k A ((spbwVarU c s i : k) * spbwVarW c qk r i + spbwVarW c qk s i) := by
        rw [hνx s, map_add, map_smul, AlgEquiv.commutes, hνx r, smul_add, smul_smul,
          Algebra.smul_def _ (algebraMap k A _), ← map_mul, add_assoc, ← map_add]
      have hRHS : νx s (νx r (x i)) =
          ((spbwVarU c s i : k) * (spbwVarU c r i : k)) • x i +
            algebraMap k A ((spbwVarU c r i : k) * spbwVarW c qk s i + spbwVarW c qk r i) := by
        rw [hνx r, map_add, map_smul, AlgEquiv.commutes, hνx s, smul_add, smul_smul,
          mul_comm (spbwVarU c r i : k) (spbwVarU c s i : k),
          Algebra.smul_def _ (algebraMap k A _), ← map_mul, add_assoc, ← map_add]
      rw [hLHS, hRHS, hcomm]
  exact fun y ↦ AlgHom.congr_fun halg y

/-- Combined automorphism existence and commutation from `TwoVarNuTConds` and
`TwoVarNuXConds`. -/
theorem twoVar_auto_of_conds {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → Fin 2 → kˣ} {b : Fin n → Fin 2 → k}
    {p : Fin n → k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (hT : TwoVarNuTConds a p q0 qk) (hX : TwoVarNuXConds a b p c q0 qk) :
    ∃ (νt : Fin 2 → (A ≃ₐ[k] A)) (νx : Fin n → (A ≃ₐ[k] A)),
      (∀ (l : Fin 2) (f : MvPolynomial (Fin 2) k), νt l (ι f) = ι f) ∧
      (∀ (l : Fin 2) (i : Fin n), νt l (x i) = (a i l : k) • x i) ∧
      (∀ (s : Fin n) (f : MvPolynomial (Fin 2) k),
        νx s (ι f) = ι ((mv2DiagAffineEquiv (a s 0) (b s 0) (a s 1) (b s 1)).symm f)) ∧
      (∀ s : Fin n, νx s (x s) = x s) ∧
      (∀ s j : Fin n, s < j → νx s (x j) = (c s j : k) • x j + algebraMap k A (qk s j s)) ∧
      (∀ s i : Fin n, i < s →
        νx s (x i) = ((c i s)⁻¹ : kˣ) • x i +
          algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s)) ∧
      (∀ l l' : Fin 2, ∀ y : A, νt l (νt l' y) = νt l' (νt l y)) ∧
      (∀ (l : Fin 2) (s : Fin n) (y : A), νt l (νx s y) = νx s (νt l y)) ∧
      (∀ (r s : Fin n) (y : A), νx r (νx s y) = νx s (νx r y)) := by
  have hνt_all := (twoVar_nuT_extends_iff hs).mpr hT
  choose νt hνtC hνtx using hνt_all
  have hνx_all := (twoVar_nuX_extends_iff hs).mpr hX
  choose νx hνxC hνxs hνxlt hνxgt using hνx_all
  exact ⟨νt, νx, hνtC, hνtx, hνxC, hνxs, hνxlt, hνxgt,
    twoVar_nu_comm_tt (h := h) νt hνtC hνtx,
    twoVar_nu_comm_tx (h := h) hX νt hνtC hνtx νx hνxC hνxs hνxlt hνxgt,
    twoVar_nu_comm_xx (h := h) hX νx hνxC hνxs hνxlt hνxgt⟩

/-- Differential smoothness from `TwoVarNuTConds`, `TwoVarNuXConds`, and off-pair vanishing
`q_{i,j}^{(s)} = 0` (`s ≠ i, j`). -/
theorem twoVar_isDifferentiallySmooth_of_conds {k A : Type*} [Field k] [CharZero k]
    [Ring A] [Algebra k A] {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → Fin 2 → kˣ} {b : Fin n → Fin 2 → k}
    {p : Fin n → k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (hT : TwoVarNuTConds a p q0 qk) (hX : TwoVarNuXConds a b p c q0 qk)
    (hqk_zero : ∀ i j s : Fin n, i < j → s ≠ i → s ≠ j → qk i j s = 0) :
    IsDifferentiallySmooth k A := by
  obtain ⟨νt, νx, hνtC, hνtx, hνxC, hνxs, hνxlt, hνxgt, hcomm_tt, hcomm_tx, hcomm_xx⟩ :=
    twoVar_auto_of_conds hs hT hX
  exact hs.isDifferentiallySmooth νt hνtC hνtx νx hνxC hνxs hνxlt hνxgt
    hcomm_tt hcomm_tx hcomm_xx hqk_zero

end GeneralTwoVar

end Papers.arxiv_2409_18947
