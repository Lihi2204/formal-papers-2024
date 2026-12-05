module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Lawson, A. Vdovina, "Generalizations
   of free monoids", arXiv:2403.18449, https://arxiv.org/abs/2403.18449. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Equidivisible
public import Papers.arxiv_2403_18449.Defs

/-!
# Basic Structure Theorems for $k$-Monoids and Free-Monoid UFP

Formalizes the foundational results from Sections 2 and 3 of Lawson and Vdovina,
*Generalizations of free monoids* (`arXiv:2403.18449`):

- Free-monoid UFP characterization (`lem:basic-UFP`, `them:one`).
- Closure of $k$-monoids and singly aligned monoids under products (`lem:prod`,
  `cor:kfree-is-kmonoid`, `lem:needed-later`, `cor:strict`).
- Cancellativity, trivial kernel, and conicality (`lem:alg-properties`).
- Repaired Levi equidivisibility property for $k$-monoids (`lem:levi`).
- Dimension reduction when `δ` is not surjective (`lem:teeth`).

## Source correspondence

- `GenFree2.tex`:
  - Free-monoid UFP characterization (L150–156, `them:one`, L234): `hasOneUFP_lengthHom`,
    `isFreeMonoid_of_hasOneUFP`, `isFreeMonoid_iff_exists_hasOneUFP`,
    `isFreeMonoid_iff_exists_isOneMonoid`
  - `lem:basic-UFP`: `equidivisible_of_hasOneUFP`, `eq_one_of_hasOneUFP`
  - `lem:prod`: `isKMonoid_prod`
  - `cor:kfree-is-kmonoid`: `isKMonoid_pi_freeMonoid`, `isSinglyAligned_pi_freeMonoid`
  - `lem:needed-later`: `isSinglyAligned_prod`
  - `lem:alg-properties`: `isCancelMul_of_isKMonoid`, `map_eq_one_iff_of_isKMonoid`,
    `isConical_of_isKMonoid`
  - `lem:levi`: `levi_factor_of_isKMonoid`, `eq_of_mul_eq_of_size_eq`
  - `lem:teeth`: `exists_pred_isKMonoid_of_not_surjective`
  - `cor:strict`: `isStrictKMonoid_pi_freeMonoid`

## Formalization Notes

- In `lem:levi` (`GenFree2.tex:318`), the literal second sentence writes `x = y` instead of
  `x = u`; we formalize the sharp statement `x = u ∧ y = v` here and prove a counterexample
  to the literal `x = y` claim in `Papers/arxiv_2403_18449/Errata.lean`.
-/

universe u v

public section

namespace Papers.arxiv_2403_18449

open PaperLib

/-! ### 1. Section 2 Results (`lem:basic-UFP`, `them:one`) -/

section FreeMonoidUFP

/-- **Lemma `lem:basic-UFP` (1)**: If $\theta \colon S \to \mathbb{N}$ satisfies the 1-dimensional
UFP, then $S$ is equidivisible. -/
theorem equidivisible_of_hasOneUFP {S : Type*} [Monoid S]
    {θ : S →* Multiplicative ℕ} (hθ : HasOneUFP θ) :
    Monoid.IsEquidivisible S := by
  intro x y u v hxy
  have hlen : Multiplicative.toAdd (θ x) + Multiplicative.toAdd (θ y) =
      Multiplicative.toAdd (θ u) + Multiplicative.toAdd (θ v) := by
    have hθxy := congrArg (fun z ↦ Multiplicative.toAdd (θ z)) hxy
    simpa [map_mul] using hθxy
  rcases lt_or_ge (Multiplicative.toAdd (θ x)) (Multiplicative.toAdd (θ u)) with hlt | hge
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hlt
    have hu_sum : Multiplicative.toAdd (θ u) = Multiplicative.toAdd (θ x) + (n + 1) := hn
    obtain ⟨x', t, hxt, hx', ht, _⟩ := hθ u (Multiplicative.toAdd (θ x)) (n + 1) hu_sum
    have hxy_sum : Multiplicative.toAdd (θ (x * y)) =
        Multiplicative.toAdd (θ x) + ((n + 1) + Multiplicative.toAdd (θ v)) := by
      have hm : Multiplicative.toAdd (θ (x * y)) =
          Multiplicative.toAdd (θ x) + Multiplicative.toAdd (θ y) := by
        simp [map_mul]
      omega
    obtain ⟨_, _, _, _, _, huniq_xy⟩ :=
      hθ (x * y) (Multiplicative.toAdd (θ x)) ((n + 1) + Multiplicative.toAdd (θ v)) hxy_sum
    have hx't : x * y = x' * (t * v) := by rw [hxy, ← mul_assoc, ← hxt]
    have htv_len : Multiplicative.toAdd (θ (t * v)) = (n + 1) + Multiplicative.toAdd (θ v) := by
      simp [map_mul, ht]
    obtain ⟨hxa, hya⟩ := huniq_xy x y rfl rfl (by omega)
    obtain ⟨hx'a, htvd⟩ := huniq_xy x' (t * v) hx't hx' htv_len
    have hx_eq : x' = x := hx'a.trans hxa.symm
    have hy_eq : t * v = y := htvd.trans hya.symm
    exact ⟨t, Or.inl ⟨by rw [hxt, hx_eq], hy_eq.symm⟩⟩
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hge
    obtain ⟨u', t, hut, hu', ht, _⟩ := hθ x (Multiplicative.toAdd (θ u)) n hn
    have hxy_sum : Multiplicative.toAdd (θ (u * v)) =
        Multiplicative.toAdd (θ u) + (n + Multiplicative.toAdd (θ y)) := by
      have hm : Multiplicative.toAdd (θ (u * v)) =
          Multiplicative.toAdd (θ u) + Multiplicative.toAdd (θ v) := by
        simp [map_mul]
      omega
    obtain ⟨_, _, _, _, _, huniq_uv⟩ :=
      hθ (u * v) (Multiplicative.toAdd (θ u)) (n + Multiplicative.toAdd (θ y)) hxy_sum
    have hu't : u * v = u' * (t * y) := by rw [← hxy, ← mul_assoc, ← hut]
    have hty_len : Multiplicative.toAdd (θ (t * y)) = n + Multiplicative.toAdd (θ y) := by
      simp [map_mul, ht]
    obtain ⟨hua, hva⟩ := huniq_uv u v rfl rfl (by omega)
    obtain ⟨hu'a, htyd⟩ := huniq_uv u' (t * y) hu't hu' hty_len
    have hu_eq : u' = u := hu'a.trans hua.symm
    have hv_eq : t * y = v := htyd.trans hva.symm
    exact ⟨t, Or.inr ⟨by rw [hut, hu_eq], hv_eq.symm⟩⟩

/-- **Lemma `lem:basic-UFP` (2)**: If $\theta \colon S \to \mathbb{N}$ satisfies the 1-dimensional
UFP, then $\theta^{-1}(0) = \{1\}$. -/
theorem eq_one_of_hasOneUFP {S : Type*} [Monoid S]
    {θ : S →* Multiplicative ℕ} (hθ : HasOneUFP θ) {e : S} (he : θ e = 1) :
    e = 1 := by
  have he0 : Multiplicative.toAdd (θ e) = 0 + 0 := by
    exact congrArg Multiplicative.toAdd he
  obtain ⟨_, _, _, _, _, huniq⟩ := hθ e 0 0 he0
  have h1 := huniq 1 e (one_mul e).symm (by simp) (by simpa using he0)
  have h2 := huniq e 1 (mul_one e).symm (by simpa using he0) (by simp)
  exact h2.1.trans h1.1.symm

/-- **Theorem `them:one`**: Any monoid equipped with a homomorphism $S \to \mathbb{N}$ satisfying
the UFP is a free monoid. -/
theorem isFreeMonoid_of_hasOneUFP {S : Type u} [Monoid S]
    {θ : S →* Multiplicative ℕ} (hθ : HasOneUFP θ) :
    Monoid.IsFreeMonoid S :=
  (Monoid.isFreeMonoid_iff_isEquidivisible S).mpr
    ⟨equidivisible_of_hasOneUFP hθ, θ, fun _ hx ↦ eq_one_of_hasOneUFP hθ hx⟩

/-- Every free monoid satisfies `HasOneUFP` with respect to word length `FreeMonoid.lengthHom α`
(`GenFree2.tex:150-156`). -/
theorem hasOneUFP_lengthHom (α : Type*) : HasOneUFP (FreeMonoid.lengthHom α) := by
  intro w m n hsum
  have hlen : w.toList.length = m + n := hsum
  refine ⟨FreeMonoid.ofList (w.toList.take m), FreeMonoid.ofList (w.toList.drop m),
    FreeMonoid.ext (List.take_append_drop m w.toList).symm,
    by change (w.toList.take m).length = m; simp [List.length_take, hlen],
    by change (w.toList.drop m).length = n; simp [List.length_drop, hlen],
    fun b c hbc hb _ ↦ ?_⟩
  have hl : w.toList = b.toList ++ c.toList := by
    simpa only [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hbc
  have hbl : b.toList.length = m := hb
  exact ⟨FreeMonoid.ext (by change b.toList = w.toList.take m; rw [hl, List.take_left' hbl]),
    FreeMonoid.ext (by change c.toList = w.toList.drop m; rw [hl, List.drop_left' hbl])⟩

/-- **Characterization of free monoids (`them:one`, `GenFree2.tex:194-200`)**: a monoid `S` is a
free monoid if and only if it admits a homomorphism `θ : S →* Multiplicative ℕ` satisfying
`HasOneUFP θ`. -/
theorem isFreeMonoid_iff_exists_hasOneUFP {S : Type u} [Monoid S] :
    Monoid.IsFreeMonoid S ↔ ∃ θ : S →* Multiplicative ℕ, HasOneUFP θ := by
  refine ⟨fun ⟨A, ⟨e⟩⟩ ↦ ⟨(FreeMonoid.lengthHom A).comp e.toMonoidHom, fun a m n hsum ↦ ?_⟩,
    fun ⟨_, hθ⟩ ↦ isFreeMonoid_of_hasOneUFP hθ⟩
  obtain ⟨b, c, hbc, hb, hc, huniq⟩ := hasOneUFP_lengthHom A (e a) m n hsum
  refine ⟨e.symm b, e.symm c, by rw [← map_mul, ← hbc, e.symm_apply_apply],
    by simpa using hb, by simpa using hc, fun b' c' hbc' hb' hc' ↦ ?_⟩
  have h1 := huniq (e b') (e c') (by rw [← map_mul, hbc']) hb' hc'
  exact ⟨by simpa using congrArg e.symm h1.1, by simpa using congrArg e.symm h1.2⟩

/-- **The $1$-monoids are precisely the free monoids (`GenFree2.tex:234`)**. -/
theorem isFreeMonoid_iff_exists_isOneMonoid {S : Type u} [Monoid S] :
    Monoid.IsFreeMonoid S ↔ ∃ δ : S →* Multiplicative (Fin 1 → ℕ), IsKMonoid δ := by
  rw [isFreeMonoid_iff_exists_hasOneUFP]
  constructor
  · rintro ⟨θ, hθ⟩
    let δ : S →* Multiplicative (Fin 1 → ℕ) :=
      { toFun := fun s ↦ Multiplicative.ofAdd fun _ ↦ Multiplicative.toAdd (θ s)
        map_one' := by
          apply Multiplicative.toAdd.injective
          ext i
          simp
        map_mul' := fun x y ↦ by
          apply Multiplicative.toAdd.injective
          ext i
          simp [map_mul] }
    refine ⟨δ, fun a m n hsum ↦ ?_⟩
    obtain ⟨b, c, hbc, hb, hc, huniq⟩ := hθ a (m 0) (n 0) (congrFun hsum 0)
    refine ⟨b, c, hbc, funext fun i ↦ ?_, funext fun i ↦ ?_, fun b' c' hbc' hb' hc' ↦
      huniq b' c' hbc' (congrFun hb' 0) (congrFun hc' 0)⟩
    · rw [Subsingleton.elim i 0]; exact hb
    · rw [Subsingleton.elim i 0]; exact hc
  · rintro ⟨δ, hδ⟩
    let θ : S →* Multiplicative ℕ :=
      { toFun := fun s ↦ Multiplicative.ofAdd (size δ s 0)
        map_one' := by
          apply Multiplicative.toAdd.injective
          simp
        map_mul' := fun x y ↦ by
          apply Multiplicative.toAdd.injective
          change size δ (x * y) 0 = size δ x 0 + size δ y 0
          simp }
    refine ⟨θ, fun a m n hsum ↦ ?_⟩
    obtain ⟨b, c, hbc, hb, hc, huniq⟩ := hδ a (fun _ ↦ m) (fun _ ↦ n)
      (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hsum)
    exact ⟨b, c, hbc, congrFun hb 0, congrFun hc 0, fun b' c' hbc' hb' hc' ↦
      huniq b' c' hbc' (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hb')
        (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hc')⟩

end FreeMonoidUFP

/-! ### 2. Section 3 Basic Theorems on $k$-Monoids -/

section KMonoidBasics

/-- **Lemma `lem:prod`**: The direct product of a $k$-monoid and an $l$-monoid is a
$(k + l)$-monoid. -/
theorem isKMonoid_prod {k l : ℕ} {S T : Type*} [Monoid S] [Monoid T]
    {δS : S →* Multiplicative (Fin k → ℕ)} {δT : T →* Multiplicative (Fin l → ℕ)}
    (hS : IsKMonoid δS) (hT : IsKMonoid δT) :
    IsKMonoid (prodSizeHom δS δT) := by
  intro ⟨s, t⟩ m n hsum
  let m₁ : Fin k → ℕ := fun i ↦ m (Fin.castAdd l i)
  let m₂ : Fin l → ℕ := fun i ↦ m (Fin.natAdd k i)
  let n₁ : Fin k → ℕ := fun i ↦ n (Fin.castAdd l i)
  let n₂ : Fin l → ℕ := fun i ↦ n (Fin.natAdd k i)
  have hs : size δS s = m₁ + n₁ := by
    ext i
    have h := congrFun hsum (Fin.castAdd l i)
    simpa [m₁, n₁] using h
  have ht : size δT t = m₂ + n₂ := by
    ext i
    have h := congrFun hsum (Fin.natAdd k i)
    simpa [m₂, n₂] using h
  obtain ⟨s₁, s₂, hs_eq, hs₁, hs₂, hs_uniq⟩ := hS s m₁ n₁ hs
  obtain ⟨t₁, t₂, ht_eq, ht₁, ht₂, ht_uniq⟩ := hT t m₂ n₂ ht
  refine ⟨(s₁, t₁), (s₂, t₂), Prod.ext hs_eq ht_eq, ?_, ?_, ?_⟩
  · ext i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa [m₁] using congrFun hs₁ i₁
    · simpa [m₂] using congrFun ht₁ i₂
  · ext i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa [n₁] using congrFun hs₂ i₁
    · simpa [n₂] using congrFun ht₂ i₂
  · rintro ⟨s₁', t₁'⟩ ⟨s₂', t₂'⟩ hp hm' hn'
    have hps : s = s₁' * s₂' := congrArg Prod.fst hp
    have hpt : t = t₁' * t₂' := congrArg Prod.snd hp
    have hs₁' : size δS s₁' = m₁ := by
      ext i; simpa [m₁] using congrFun hm' (Fin.castAdd l i)
    have hs₂' : size δS s₂' = n₁ := by
      ext i; simpa [n₁] using congrFun hn' (Fin.castAdd l i)
    have ht₁' : size δT t₁' = m₂ := by
      ext i; simpa [m₂] using congrFun hm' (Fin.natAdd k i)
    have ht₂' : size δT t₂' = n₂ := by
      ext i; simpa [n₂] using congrFun hn' (Fin.natAdd k i)
    obtain ⟨rfl, rfl⟩ := hs_uniq s₁' s₂' hps hs₁' hs₂'
    obtain ⟨rfl, rfl⟩ := ht_uniq t₁' t₂' hpt ht₁' ht₂'
    exact ⟨rfl, rfl⟩

/-- **Corollary `cor:kfree-is-kmonoid` (part 1)**: A finite direct product
$A_1^{\ast} \times \dots \times A_k^{\ast}$ of free monoids is a $k$-monoid. -/
theorem isKMonoid_pi_freeMonoid {k : ℕ} (A : Fin k → Type*) :
    IsKMonoid (piFreeMonoidSizeHom A) := by
  intro x m n hsum
  have hlen : ∀ i : Fin k, (x i).toList.length = m i + n i := fun i ↦ congrFun hsum i
  refine ⟨fun i ↦ FreeMonoid.ofList ((x i).toList.take (m i)),
    fun i ↦ FreeMonoid.ofList ((x i).toList.drop (m i)), ?_, ?_, ?_, ?_⟩
  · ext i : 1
    apply FreeMonoid.toListEquiv.injective
    change (x i).toList = (x i).toList.take (m i) ++ (x i).toList.drop (m i)
    exact (List.take_append_drop (m i) (x i).toList).symm
  · ext i
    simp [List.length_take, hlen i]
  · ext i
    simp [List.length_drop, hlen i]
  · rintro b c hbc hb hc
    constructor <;> (ext i : 1; apply FreeMonoid.toListEquiv.injective)
    · have hl : (x i).toList = (b i).toList ++ (c i).toList := by
        have h := congrArg (fun f : (i : Fin k) → FreeMonoid (A i) ↦ (f i).toList) hbc
        simpa [Pi.mul_apply, FreeMonoid.toList_mul] using h
      have hbl : (b i).toList.length = m i := congrFun hb i
      change (b i).toList = (x i).toList.take (m i)
      rw [hl, List.take_left' hbl]
    · have hl : (x i).toList = (b i).toList ++ (c i).toList := by
        have h := congrArg (fun f : (i : Fin k) → FreeMonoid (A i) ↦ (f i).toList) hbc
        simpa [Pi.mul_apply, FreeMonoid.toList_mul] using h
      have hbl : (b i).toList.length = m i := congrFun hb i
      change (c i).toList = (x i).toList.drop (m i)
      rw [hl, List.drop_left' hbl]

/-- **Lemma `lem:needed-later`**: The direct product of two singly aligned monoids is singly
aligned. -/
theorem isSinglyAligned_prod {S T : Type*} [Monoid S] [Monoid T]
    (hS : IsSinglyAligned S) (hT : IsSinglyAligned T) :
    IsSinglyAligned (S × T) := by
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨⟨z₁, z₂⟩, ⟨⟨u₁, u₂⟩, hu⟩, ⟨⟨v₁, v₂⟩, hv⟩⟩
  have h1 : (rightPrincipal S a₁ ∩ rightPrincipal S b₁).Nonempty :=
    ⟨z₁, ⟨u₁, congrArg Prod.fst hu⟩, ⟨v₁, congrArg Prod.fst hv⟩⟩
  have h2 : (rightPrincipal T a₂ ∩ rightPrincipal T b₂).Nonempty :=
    ⟨z₂, ⟨u₂, congrArg Prod.snd hu⟩, ⟨v₂, congrArg Prod.snd hv⟩⟩
  obtain ⟨c₁, hc₁⟩ := hS a₁ b₁ h1
  obtain ⟨c₂, hc₂⟩ := hT a₂ b₂ h2
  refine ⟨(c₁, c₂), ?_⟩
  ext ⟨w₁, w₂⟩
  simp only [Set.mem_inter_iff, mem_rightPrincipal_iff, Prod.exists, Prod.mk_mul_mk, Prod.ext_iff]
  constructor
  · rintro ⟨⟨x₁, x₂, hx₁, hx₂⟩, ⟨y₁, y₂, hy₁, hy₂⟩⟩
    have hw₁ : w₁ ∈ rightPrincipal S a₁ ∩ rightPrincipal S b₁ :=
      ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩
    have hw₂ : w₂ ∈ rightPrincipal T a₂ ∩ rightPrincipal T b₂ :=
      ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩
    rw [hc₁] at hw₁
    rw [hc₂] at hw₂
    obtain ⟨t₁, ht₁⟩ := hw₁
    obtain ⟨t₂, ht₂⟩ := hw₂
    exact ⟨t₁, t₂, ht₁, ht₂⟩
  · rintro ⟨t₁, t₂, ht₁, ht₂⟩
    have hw₁ : w₁ ∈ rightPrincipal S c₁ := ⟨t₁, ht₁⟩
    have hw₂ : w₂ ∈ rightPrincipal T c₂ := ⟨t₂, ht₂⟩
    rw [← hc₁] at hw₁
    rw [← hc₂] at hw₂
    obtain ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ := hw₁
    obtain ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ := hw₂
    exact ⟨⟨x₁, x₂, hx₁, hx₂⟩, ⟨y₁, y₂, hy₁, hy₂⟩⟩

/-- A free monoid is singly aligned. -/
theorem isSinglyAligned_freeMonoid (α : Type*) : IsSinglyAligned (FreeMonoid α) := by
  intro a b ⟨c, ⟨u, hu⟩, ⟨v, hv⟩⟩
  have heq : a * u = b * v := hu.symm.trans hv
  obtain ⟨t, ⟨hba, _⟩ | ⟨hab, _⟩⟩ := FreeMonoid.isEquidivisible α a u b v heq
  · refine ⟨b, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, mem_rightPrincipal_iff]
    refine ⟨fun h ↦ h.2, fun ⟨s, hs⟩ ↦ ⟨⟨t * s, by rw [hs, hba, mul_assoc]⟩, ⟨s, hs⟩⟩⟩
  · refine ⟨a, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, mem_rightPrincipal_iff]
    refine ⟨fun h ↦ h.1, fun ⟨s, hs⟩ ↦ ⟨⟨s, hs⟩, ⟨t * s, by rw [hs, hab, mul_assoc]⟩⟩⟩

/-- **Corollary `cor:kfree-is-kmonoid` (part 2)**: A finite direct product
$A_1^{\ast} \times \dots \times A_k^{\ast}$ of free monoids is singly aligned. -/
theorem isSinglyAligned_pi_freeMonoid {k : ℕ} (A : Fin k → Type*) :
    IsSinglyAligned ((i : Fin k) → FreeMonoid (A i)) := by
  rintro a b ⟨c, ⟨u, hu⟩, ⟨v, hv⟩⟩
  have hcomp : ∀ i : Fin k, ∃ ci : FreeMonoid (A i),
      rightPrincipal (FreeMonoid (A i)) (a i) ∩ rightPrincipal (FreeMonoid (A i)) (b i) =
        rightPrincipal (FreeMonoid (A i)) ci := by
    intro i
    exact isSinglyAligned_freeMonoid (A i) (a i) (b i)
      ⟨c i, ⟨u i, congrFun hu i⟩, ⟨v i, congrFun hv i⟩⟩
  choose f hf using hcomp
  refine ⟨f, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, mem_rightPrincipal_iff]
  constructor
  · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    have hi : ∀ i : Fin k, ∃ ti : FreeMonoid (A i), x i = f i * ti := by
      intro i
      have hxi : x i ∈ rightPrincipal (FreeMonoid (A i)) (a i) ∩
          rightPrincipal (FreeMonoid (A i)) (b i) :=
        ⟨⟨x₁ i, congrFun hx₁ i⟩, ⟨x₂ i, congrFun hx₂ i⟩⟩
      rw [hf i] at hxi
      exact hxi
    choose t ht using hi
    exact ⟨t, funext ht⟩
  · rintro ⟨t, rfl⟩
    have hi : ∀ i : Fin k, f i * t i ∈ rightPrincipal (FreeMonoid (A i)) (a i) ∩
        rightPrincipal (FreeMonoid (A i)) (b i) := by
      intro i
      rw [hf i]
      exact ⟨t i, rfl⟩
    exact ⟨⟨fun i ↦ (hi i).1.choose, funext fun i ↦ (hi i).1.choose_spec⟩,
      ⟨fun i ↦ (hi i).2.choose, funext fun i ↦ (hi i).2.choose_spec⟩⟩

/-- **Lemma `lem:alg-properties` (1)**: Every $k$-monoid is two-sided cancellative. -/
theorem isCancelMul_of_isKMonoid {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ) :
    IsCancelMul S where
  mul_left_cancel x y v h := by
    have hsy : size δ y = size δ v := by
      have hm := congrArg (size δ) h
      simp only [size_mul] at hm
      ext i
      have hmi := congrFun hm i
      simp only [Pi.add_apply] at hmi
      omega
    exact (hδ.eq_of_mul_eq h rfl hsy).2
  mul_right_cancel a b c h := by
    change b * a = c * a at h
    have hsb : size δ b = size δ c := by
      have hm := congrArg (size δ) h
      simp only [size_mul] at hm
      ext i
      have hmi := congrFun hm i
      simp only [Pi.add_apply] at hmi
      omega
    exact (hδ.eq_of_mul_eq h hsb rfl).1

/-- **Lemma `lem:alg-properties` (2)**: In a $k$-monoid `(S, δ)`, $\delta(a) = \mathbf{0}$ if
and only if $a = 1$. -/
theorem map_eq_one_iff_of_isKMonoid {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ) {a : S} :
    δ a = 1 ↔ a = 1 := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ by rw [ha, map_one]⟩
  have h0 : size δ a = 0 + 0 := by
    have := congrArg Multiplicative.toAdd ha
    simpa [size_def] using this
  obtain ⟨_, _, _, _, _, huniq⟩ := hδ a 0 0 h0
  have h1 := huniq 1 a (one_mul a).symm (by simp) (by simpa [size_def] using ha)
  have h2 := huniq a 1 (mul_one a).symm (by simpa [size_def] using ha) (by simp)
  exact h2.1.trans h1.1.symm

theorem size_eq_zero_iff_of_isKMonoid {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ) {a : S} :
    size δ a = 0 ↔ a = 1 := by
  rw [size_def, ← map_eq_one_iff_of_isKMonoid hδ]
  exact ⟨fun h ↦ Multiplicative.toAdd.injective (by simpa using h),
    fun h ↦ by simp [h]⟩

/-- **Lemma `lem:alg-properties` (3, strong form)**: In a $k$-monoid, $x y = 1$ implies
$x = 1$ and $y = 1$. -/
theorem mul_eq_one_iff_of_isKMonoid {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ) {x y : S} :
    x * y = 1 ↔ x = 1 ∧ y = 1 := by
  refine ⟨fun hxy ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy, mul_one]⟩
  have hsum : size δ x + size δ y = 0 := by
    rw [← size_mul, hxy, size_one]
  have hx0 : size δ x = 0 := by
    ext i
    have h := congrFun hsum i
    simp only [Pi.add_apply, Pi.zero_apply] at h ⊢
    omega
  have hy0 : size δ y = 0 := by
    ext i
    have h := congrFun hsum i
    simp only [Pi.add_apply, Pi.zero_apply] at h ⊢
    omega
  exact ⟨(size_eq_zero_iff_of_isKMonoid hδ).mp hx0,
    (size_eq_zero_iff_of_isKMonoid hδ).mp hy0⟩

/-- **Lemma `lem:alg-properties` (3)**: Every $k$-monoid is conical (trivial group of units). -/
theorem isConical_of_isKMonoid {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ) :
    Monoid.IsConical S := by
  rw [Monoid.isConical_iff_isUnit_eq_one]
  rintro x ⟨u, rfl⟩
  exact ((mul_eq_one_iff_of_isKMonoid hδ).mp u.val_inv).1

/-- **Lemma `lem:levi` (1)**: In a $k$-monoid, if $x y = u v$ and $\delta(x) \ge \delta(u)$,
there exists $t \in S$ (necessarily unique) with $x = u t$ and $v = t y$. -/
theorem levi_factor_of_isKMonoid {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ)
    {x y u v : S} (hxy : x * y = u * v) (hdu : size δ u ≤ size δ x) :
    ∃ t : S, x = u * t ∧ v = t * y := by
  let r : Fin k → ℕ := size δ x - size δ u
  have hr : size δ x = size δ u + r := by
    ext i
    have hi : size δ u i ≤ size δ x i := hdu i
    change size δ x i = size δ u i + (size δ x i - size δ u i)
    omega
  obtain ⟨u', t, hxt, hu', ht⟩ := hδ.exists_mul hr
  have hmul : u' * (t * y) = u * v := by rw [← mul_assoc, ← hxt, hxy]
  have hty : size δ (t * y) = size δ v := by
    have hm := congrArg (size δ) hxy
    simp only [size_mul] at hm
    ext i
    have hmi := congrFun hm i
    have hri := congrFun hr i
    have hti := congrFun ht i
    simp only [Pi.add_apply] at hmi hri
    rw [size_mul]
    change size δ t i + size δ y i = size δ v i
    omega
  obtain ⟨rfl, rfl⟩ := hδ.eq_of_mul_eq hmul hu' hty
  exact ⟨t, hxt, rfl⟩

/-- **Lemma `lem:levi` (2, sharp repair)**: In a $k$-monoid, if $x y = u v$ and
$\delta(x) = \delta(u)$, then $x = u$ and $y = v$. -/
theorem eq_of_mul_eq_of_size_eq {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ)
    {x y u v : S} (hxy : x * y = u * v) (hsize : size δ x = size δ u) :
    x = u ∧ y = v := by
  obtain ⟨t, hxt, hvt⟩ := levi_factor_of_isKMonoid hδ hxy hsize.ge
  have ht0 : size δ t = 0 := by
    have h := congrArg (size δ) hxt
    rw [size_mul] at h
    ext i
    have hi := congrFun h i
    have hsi := congrFun hsize i
    simp only [Pi.add_apply] at hi
    change size δ t i = 0
    omega
  have ht1 : t = 1 := (size_eq_zero_iff_of_isKMonoid hδ).mp ht0
  rw [ht1, mul_one] at hxt
  rw [ht1, one_mul] at hvt
  exact ⟨hxt, hvt.symm⟩

private lemma exists_mem_range_eq_basisVec_false_of_not_surj {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hnot : ¬ Function.Surjective δ) :
    ∃ i₀ : Fin k, ∀ s : S, size δ s ≠ basisVec i₀ := by
  by_contra hall
  push Not at hall
  choose f hf using hall
  apply hnot
  intro v
  let m : Fin k → ℕ := Multiplicative.toAdd v
  let w : S := ((List.finRange k).map fun i ↦ f i ^ m i).prod
  have hlist : ∀ (l : List (Fin k)),
      size δ ((l.map fun i ↦ f i ^ m i).prod) =
        (l.map fun i ↦ m i • basisVec i).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      have hpow : ∀ n : ℕ, size δ (f i ^ n) = n • basisVec i := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn => rw [pow_succ, size_mul, ihn, hf i, succ_nsmul]
      simp [List.map_cons, List.prod_cons, List.sum_cons, size_mul, hpow, ih]
  refine ⟨w, ?_⟩
  apply Multiplicative.toAdd.injective
  change size δ w = m
  rw [hlist (List.finRange k)]
  ext j
  have hsum_eval : ∀ (l : List (Fin k)) (g : Fin k → Fin k → ℕ),
      (l.map g).sum j = (l.map fun i ↦ g i j).sum := by
    intro l g
    induction l with
    | nil => simp
    | cons i l ih => simp [ih]
  rw [hsum_eval]
  have hsingle : ∀ (l : List (Fin k)), l.Nodup → j ∈ l →
      (l.map fun i ↦ (m i • basisVec i) j).sum = m j := by
    intro l hl hj
    induction l with
    | nil => simp at hj
    | cons i l ih =>
      rw [List.nodup_cons] at hl
      have hterm : ∀ i' : Fin k, (m i' • basisVec i') j = if j = i' then m i' else 0 := by
        intro i'
        simp [basisVec_apply]
      simp only [List.map_cons, List.sum_cons, hterm]
      rcases List.mem_cons.mp hj with rfl | hj'
      · have hzero : (l.map fun i' ↦ if j = i' then m i' else 0).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          rcases List.mem_map.mp hx with ⟨i', hi', rfl⟩
          have hne : j ≠ i' := fun hji ↦ hl.1 (hji ▸ hi')
          simp [hne]
        simp [hzero]
      · have hne : j ≠ i := fun hji ↦ hl.1 (hji ▸ hj')
        have hrec : (l.map fun i' ↦ if j = i' then m i' else 0).sum = m j := by
          simpa [hterm] using ih hl.2 hj'
        simp [hne, hrec]
  exact hsingle (List.finRange k) (List.nodup_finRange k) (List.mem_finRange j)

/-- **Lemma `lem:teeth`**: If `(S, δ)` is a $k$-monoid and `δ` is not surjective, then there
exists `δ' : S →* Multiplicative (Fin (k - 1) → ℕ)` making `S` a `(k - 1)`-monoid. -/
theorem exists_pred_isKMonoid_of_not_surjective {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ)
    (hnot : ¬ Function.Surjective δ) :
    ∃ δ' : S →* Multiplicative (Fin (k - 1) → ℕ), IsKMonoid δ' := by
  cases k with
  | zero =>
    exfalso
    apply hnot
    intro v
    refine ⟨1, ?_⟩
    apply Multiplicative.toAdd.injective
    ext i
    exact i.elim0
  | succ k' =>
    obtain ⟨i₀, hi₀⟩ := exists_mem_range_eq_basisVec_false_of_not_surj hnot
    have hzero : ∀ s : S, size δ s i₀ = 0 := by
      intro s
      by_contra hnz
      have hle : basisVec i₀ ≤ size δ s := by
        intro j
        rw [basisVec_apply]
        split_ifs with hj
        · subst hj; exact Nat.pos_of_ne_zero hnz
        · exact Nat.zero_le _
      let r : Fin (k' + 1) → ℕ := size δ s - basisVec i₀
      have hr : size δ s = basisVec i₀ + r := by
        ext j
        exact (Nat.add_sub_of_le (hle j)).symm
      obtain ⟨s₁, _, _, hs₁, _⟩ := hδ.exists_mul hr
      exact hi₀ s₁ hs₁
    let δ' : S →* Multiplicative (Fin k' → ℕ) :=
      { toFun := fun s ↦ Multiplicative.ofAdd (fun j ↦ size δ s (i₀.succAbove j))
        map_one' := by
          apply Multiplicative.toAdd.injective
          ext j
          simp
        map_mul' := fun x y ↦ by
          apply Multiplicative.toAdd.injective
          ext j
          simp [size_mul] }
    refine ⟨δ', ?_⟩
    intro a m' n' hsum'
    let m : Fin (k' + 1) → ℕ := i₀.insertNth 0 m'
    let n : Fin (k' + 1) → ℕ := i₀.insertNth 0 n'
    have hsum : size δ a = m + n := by
      ext i
      refine i₀.succAboveCases ?_ (fun j ↦ ?_) i
      · simp [m, n, hzero a]
      · have h := congrFun hsum' j
        simpa [δ', size_def, m, n, Fin.insertNth_apply_succAbove] using h
    obtain ⟨b, c, hab, hb, hc, huniq⟩ := hδ a m n hsum
    have hb' : size δ' b = m' := by
      ext j
      have h := congrFun hb (i₀.succAbove j)
      simpa [δ', size_def, m, Fin.insertNth_apply_succAbove] using h
    have hc' : size δ' c = n' := by
      ext j
      have h := congrFun hc (i₀.succAbove j)
      simpa [δ', size_def, n, Fin.insertNth_apply_succAbove] using h
    refine ⟨b, c, hab, hb', hc', fun b' c' hab' hb'' hc'' ↦ ?_⟩
    have hb_full : size δ b' = m := by
      ext i
      refine i₀.succAboveCases (by simp [m, hzero b']) (fun j ↦ ?_) i
      have h := congrFun hb'' j
      simpa [δ', size_def, m, Fin.insertNth_apply_succAbove] using h
    have hc_full : size δ c' = n := by
      ext i
      refine i₀.succAboveCases (by simp [n, hzero c']) (fun j ↦ ?_) i
      have h := congrFun hc'' j
      simpa [δ', size_def, n, Fin.insertNth_apply_succAbove] using h
    exact huniq b' c' hab' hb_full hc_full

/-- **Corollary `cor:strict`**: A finite direct product
$A_1^{\ast} \times \dots \times A_k^{\ast}$ of nonempty alphabets is a strict, singly aligned
$k$-monoid. -/
theorem isStrictKMonoid_pi_freeMonoid {k : ℕ} (A : Fin k → Type*)
    [hA : ∀ i : Fin k, Nonempty (A i)] :
    IsStrictKMonoid (piFreeMonoidSizeHom A) ∧
      IsSinglyAligned ((i : Fin k) → FreeMonoid (A i)) := by
  refine ⟨⟨isKMonoid_pi_freeMonoid A, fun v ↦ ?_⟩, isSinglyAligned_pi_freeMonoid A⟩
  let m : Fin k → ℕ := Multiplicative.toAdd v
  refine ⟨fun i ↦ FreeMonoid.ofList (List.replicate (m i) (hA i).some), ?_⟩
  apply Multiplicative.toAdd.injective
  ext i
  simp [piFreeMonoidSizeHom_def, m]

end KMonoidBasics

end Papers.arxiv_2403_18449
