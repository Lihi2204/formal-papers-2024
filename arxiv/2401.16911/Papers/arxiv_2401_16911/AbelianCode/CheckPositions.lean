module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José Joaquín Bernal, "Generalized Reed-Muller codes: A new construction of information sets",
   arXiv:2401.16911 (v1), https://arxiv.org/abs/2401.16911. Original paper copyright (c) 2024
   José Joaquín Bernal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2401_16911.AbelianCode.Dimension

/-!
# Suitable Representatives, Orbit Multiplicity, and Check-Position Diagrams

Continuation of Section III (`\label{2dimcyclic}`) of José Joaquín Bernal,
*"Generalized Reed-Muller codes: A new construction of information sets"* (`arXiv:2401.16911v1`):
transport of $q$-cyclotomic cosets and $q$-orbits across additive isomorphisms
$T : \mathbb{Z}_n \simeq_+ \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$, suitable sets of
representatives (`IsSuitableRepresentatives`, Definition 7 `\label{suitable}`), $T_1$-equivalence
classes $\mathcal{O}(u)$ and representatives $\mathcal{U}$ (`equivClassO`,
`IsEquivRepresentatives`, Definition 8 `\label{defU}`), Remark 9 on $C_{r_1}(e) = C_{r_1}(u)$
(`main.tex` lines 214–217), orbit multiplicities $M(u)$ (`orbitMultiplicity`), descending
multiplicity levels $f_1 > \dots > f_s > 0 = f_{s+1}$ (`multiplicityLevels`) and cumulative
widths $g_k$ (`cumulativeWidth`), the check-position set $\Gamma(\mathcal{C})$
(`abelianCheckPositions`), its exact cardinality `card_abelianCheckPositions`, and the vanishing
uniqueness theorem `eq_zero_of_mem_abelianCodeOfDefiningSet_of_notMem_abelianCheckPositions`.

## Main declarations

* `Papers.«arxiv-2401.16911».IsSuitableRepresentatives`,
  `Papers.«arxiv-2401.16911».exists_isSuitableRepresentatives`.
* `Papers.«arxiv-2401.16911».equivClassO`,
  `Papers.«arxiv-2401.16911».IsEquivRepresentatives`,
  `Papers.«arxiv-2401.16911».exists_isEquivRepresentatives`,
  `Papers.«arxiv-2401.16911».existsUnique_mem_U_fst_eq`.
* `Papers.«arxiv-2401.16911».orbitMultiplicity`,
  `Papers.«arxiv-2401.16911».card_fiber_eq_orbitMultiplicity`,
  `Papers.«arxiv-2401.16911».cumulativeWidth`,
  `Papers.«arxiv-2401.16911».multiplicityLevels`,
  `Papers.«arxiv-2401.16911».abelianCheckPositions`,
  `Papers.«arxiv-2401.16911».mem_abelianCheckPositions_iff_multiplicityLevels`,
  `Papers.«arxiv-2401.16911».card_abelianCheckPositions`.

## Source correspondence

* `main.tex`: Definition 7 (`\label{suitable}`, lines 195–197),
  Definition 8 (`\label{defU}`, lines 203–212), Remark 9 (lines 214–217), and check-position
  construction in Theorem 10 (`\label{infosetabelian}`, lines 221–240).
-/

public section

namespace Papers.arxiv_2401_16911

open Finset Polynomial

/-! ### 1. Suitable representatives, equivalence classes $\mathcal{O}(u)$, and multiplicity -/

section SuitableRepresentatives

variable {F E : Type*} {q n r r₁ r₂ : ℕ}

lemma addEquiv_eq_val_mul_one [NeZero n] (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (a : ZMod n) :
    T a = ((a.val : ZMod r₁) * (T 1).1, (a.val : ZMod r₂) * (T 1).2) := by
  have ha : a.val • (1 : ZMod n) = a := by rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  conv_lhs => rw [← ha, map_nsmul]
  ext <;> simp [nsmul_eq_mul]

/-- An additive isomorphism $T : \mathbb{Z}_n \simeq_+ \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$
commutes with coordinatewise multiplication by any integer scalar $k$. -/
theorem addEquiv_mul_natCast (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (a : ZMod n) (k : ℕ) :
    T (a * (k : ZMod n)) = ((T a).1 * (k : ZMod r₁), (T a).2 * (k : ZMod r₂)) := by
  have hk : a * (k : ZMod n) = k • a := by rw [nsmul_eq_mul, mul_comm]
  rw [hk, map_nsmul]
  ext <;> simp [nsmul_eq_mul, mul_comm]

private lemma addEquiv_mul_natCast_pow (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (a : ZMod n) (q i : ℕ) :
    T (a * (q : ZMod n) ^ i) = ((T a).1 * (q : ZMod r₁) ^ i, (T a).2 * (q : ZMod r₂) ^ i) := by
  simpa only [Nat.cast_pow] using addEquiv_mul_natCast T a (q ^ i)

/-- Under an additive isomorphism $T : \mathbb{Z}_n \simeq_+ \mathbb{Z}_{r_1} \times
\mathbb{Z}_{r_2}$, $(T(1))_1$ is a unit in $\mathbb{Z}_{r_1}$. -/
theorem isUnit_fst_one_addEquiv [NeZero n] (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) :
    IsUnit (T 1).1 := by
  refine IsUnit.of_mul_eq_one ((T.symm (1, 0)).val : ZMod r₁) ?_
  have h := congrArg Prod.fst (addEquiv_eq_val_mul_one T (T.symm (1, 0)))
  rw [T.apply_symm_apply] at h
  simpa [mul_comm] using h.symm

/-- Under an additive isomorphism $T : \mathbb{Z}_n \simeq_+ \mathbb{Z}_{r_1} \times
\mathbb{Z}_{r_2}$, $(T(1))_2$ is a unit in $\mathbb{Z}_{r_2}$. -/
theorem isUnit_snd_one_addEquiv [NeZero n] (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) :
    IsUnit (T 1).2 := by
  refine IsUnit.of_mul_eq_one ((T.symm (0, 1)).val : ZMod r₂) ?_
  have h := congrArg Prod.snd (addEquiv_eq_val_mul_one T (T.symm (0, 1)))
  rw [T.apply_symm_apply] at h
  simpa [mul_comm] using h.symm

/-- Under an additive isomorphism $T : \mathbb{Z}_n \simeq_+ \mathbb{Z}_{r_1} \times
\mathbb{Z}_{r_2}$, two elements $a, b \in \mathbb{Z}_n$ have $T_1(a) = T_1(b)$ if and only if
$a \equiv b \pmod{r_1}$. -/
theorem fst_apply_eq_iff_natCast_eq [NeZero n] (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (a b : ZMod n) :
    (T a).1 = (T b).1 ↔ (a.val : ZMod r₁) = (b.val : ZMod r₁) := by
  rw [congrArg Prod.fst (addEquiv_eq_val_mul_one T a),
    congrArg Prod.fst (addEquiv_eq_val_mul_one T b)]
  exact (isUnit_fst_one_addEquiv T).mul_left_inj

/-- Under an additive isomorphism $T : \mathbb{Z}_n \simeq_+ \mathbb{Z}_{r_1} \times
\mathbb{Z}_{r_2}$, two elements $a, b \in \mathbb{Z}_n$ have $T_2(a) = T_2(b)$ if and only if
$a \equiv b \pmod{r_2}$. -/
theorem snd_apply_eq_iff_natCast_eq [NeZero n] (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (a b : ZMod n) :
    (T a).2 = (T b).2 ↔ (a.val : ZMod r₂) = (b.val : ZMod r₂) := by
  rw [congrArg Prod.snd (addEquiv_eq_val_mul_one T a),
    congrArg Prod.snd (addEquiv_eq_val_mul_one T b)]
  exact (isUnit_snd_one_addEquiv T).mul_left_inj

/-- An additive isomorphism $T : \mathbb{Z}_n \simeq_+ \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$
maps `ZMod.cyclotomicCoset n q a` onto `qOrbit q r₁ r₂ (T a)`. -/
theorem map_cyclotomicCoset_eq_qOrbit [NeZero n] [NeZero r₁] [NeZero r₂]
    (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (a : ZMod n) :
    (ZMod.cyclotomicCoset n q a).map T.toEquiv.toEmbedding = qOrbit q r₁ r₂ (T a) := by
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, ZMod.mem_cyclotomicCoset, mem_qOrbit_iff]
  refine ⟨fun ⟨b, ⟨i, hi⟩, hbx⟩ ↦ ⟨i, ?_⟩,
    fun ⟨i, hi⟩ ↦ ⟨a * (q : ZMod n) ^ i, ⟨i, rfl⟩, ?_⟩⟩
  · rw [← hbx, hi]; exact (addEquiv_mul_natCast_pow T a q i).symm
  · change T (a * (q : ZMod n) ^ i) = x; rw [addEquiv_mul_natCast_pow, hi]

/-- Projecting the image of `ZMod.cyclotomicCoset n q a` under $T_1$ yields
`ZMod.cyclotomicCoset r₁ q (T a).1`. -/
theorem image_fst_cyclotomicCoset_eq [NeZero n] [NeZero r₁] [NeZero r₂]
    (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (a : ZMod n) :
    (ZMod.cyclotomicCoset n q a).image (fun z ↦ (T z).1) =
      ZMod.cyclotomicCoset r₁ q (T a).1 := by
  rw [← image_fst_qOrbit (q := q) (r₂ := r₂) (T a), ← map_cyclotomicCoset_eq_qOrbit T a]
  ext x
  simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ ⟨T a, ⟨a, ha, rfl⟩, hax⟩,
    fun ⟨_, ⟨a, ha, rfl⟩, hax⟩ ↦ ⟨a, ha, hax⟩⟩

/-- Under $T : \mathbb{Z}_n \simeq_+ \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$, $T(\overline{D^*})$
is a complete set of $q$-orbit representatives of $T(D^*)$ if and only if $\overline{D^*}$ is a
complete set of $q$-cyclotomic coset representatives of $D^*$. -/
theorem isQOrbitRepresentatives_map_iff [NeZero n] [NeZero r₁] [NeZero r₂]
    (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (Dstar Dbar : Finset (ZMod n)) :
    IsQOrbitRepresentatives q r₁ r₂ (Dstar.map T.toEquiv.toEmbedding)
      (Dbar.map T.toEquiv.toEmbedding) ↔ IsCyclotomicCosetRepresentatives q n Dstar Dbar := by
  have hmem : ∀ z y : ZMod n,
      T z ∈ qOrbit q r₁ r₂ (T y) ↔ z ∈ ZMod.cyclotomicCoset n q y := fun z y ↦ by
    rw [← map_cyclotomicCoset_eq_qOrbit T y, Finset.mem_map]
    exact ⟨fun ⟨w, hw, hzw⟩ ↦ T.injective hzw ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
  simp only [isQOrbitRepresentatives_iff, isCyclotomicCosetRepresentatives_iff,
    Finset.map_subset_map, Finset.mem_map, Equiv.coe_toEmbedding]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨hcov, hind⟩ ↦ ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩,
      fun ⟨hcov, hind⟩ ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨p, ⟨y, hy, hyp⟩, hxy⟩ := hcov (T x) ⟨x, hx, rfl⟩
    rw [← hyp] at hxy
    exact ⟨y, hy, (hmem x y).mp hxy⟩
  · exact T.injective (hind (T x) ⟨x, hx, rfl⟩ (T y) ⟨y, hy, rfl⟩ ((hmem x y).mpr hxy))
  · rintro p ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hcov x hx
    exact ⟨T y, ⟨y, hy, rfl⟩, (hmem x y).mpr hxy⟩
  · rintro p ⟨x, hx, rfl⟩ q ⟨y, hy, rfl⟩ hxy
    congr 1
    exact hind x hx y hy ((hmem x y).mp hxy)

/-- A subset $\overline{D^*} \subseteq D^* \subseteq \mathbb{Z}_n$ is a suitable set of
representatives of $D^*$ with respect to $T : \mathbb{Z}_n \simeq_+ \mathbb{Z}_{r_1} \times
\mathbb{Z}_{r_2}$ if $\overline{D^*}$ is a complete set of $q$-cyclotomic coset representatives
of $D^*$ modulo $n$ and $T(\overline{D^*})$ is a set of restricted representatives of $T(D^*)$. -/
def IsSuitableRepresentatives (q n r₁ r₂ : ℕ) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    (Dstar Dbar : Finset (ZMod n)) : Prop :=
  IsCyclotomicCosetRepresentatives q n Dstar Dbar ∧
    IsRestrictedRepresentatives q r₁ r₂ (Dstar.map T.toEquiv.toEmbedding)
      (Dbar.map T.toEquiv.toEmbedding)

/-- Defining equation for `IsSuitableRepresentatives`. -/
theorem isSuitableRepresentatives_def (q n r₁ r₂ : ℕ) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    (Dstar Dbar : Finset (ZMod n)) :
    IsSuitableRepresentatives q n r₁ r₂ T Dstar Dbar ↔
      IsCyclotomicCosetRepresentatives q n Dstar Dbar ∧
        IsRestrictedRepresentatives q r₁ r₂ (Dstar.map T.toEquiv.toEmbedding)
          (Dbar.map T.toEquiv.toEmbedding) :=
  Iff.rfl

@[simp, grind =]
theorem isSuitableRepresentatives_iff {T : ZMod n ≃+ ZMod r₁ × ZMod r₂}
    {Dstar Dbar : Finset (ZMod n)} :
    IsSuitableRepresentatives q n r₁ r₂ T Dstar Dbar ↔
      IsCyclotomicCosetRepresentatives q n Dstar Dbar ∧
        IsRestrictedRepresentatives q r₁ r₂ (Dstar.map T.toEquiv.toEmbedding)
          (Dbar.map T.toEquiv.toEmbedding) :=
  Iff.rfl

/-- Characterization of `IsSuitableRepresentatives` in terms of $q$-cyclotomic coset
representatives modulo $n$ and modulo $r_1$ under $T_1$. -/
theorem isSuitableRepresentatives_iff_isCyclotomicCosetRepresentatives_image_fst
    [NeZero n] [NeZero r₁] [NeZero r₂] (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    (Dstar Dbar : Finset (ZMod n)) :
    IsSuitableRepresentatives q n r₁ r₂ T Dstar Dbar ↔
      IsCyclotomicCosetRepresentatives q n Dstar Dbar ∧
        IsCyclotomicCosetRepresentatives q r₁ (Dstar.image (fun x ↦ (T x).1))
          (Dbar.image (fun x ↦ (T x).1)) := by
  have himg : ∀ S : Finset (ZMod n),
      (S.map T.toEquiv.toEmbedding).image Prod.fst = S.image (fun x ↦ (T x).1) := fun S ↦ by
    ext x
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hax⟩ ↦ ⟨a, ha, hax⟩,
      fun ⟨a, ha, hax⟩ ↦ ⟨T a, ⟨a, ha, rfl⟩, hax⟩⟩
  rw [isSuitableRepresentatives_iff, isRestrictedRepresentatives_iff,
    isQOrbitRepresentatives_map_iff, himg Dstar, himg Dbar, and_self_left]

/-- Every $q$-cyclotomic-coset-closed defining set $D^* \subseteq \mathbb{Z}_n$ (with
$\gcd(q, n) = \gcd(q, r_1) = 1$) admits a suitable set of representatives
$\overline{D^*} \subseteq D^*$. -/
theorem exists_isSuitableRepresentatives [NeZero n] [NeZero r₁] [NeZero r₂]
    (hqn : Nat.Coprime q n) (hq₁ : Nat.Coprime q r₁) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    {Dstar : Finset (ZMod n)} (hDstar : IsCyclotomicCosetClosed q n Dstar) :
    ∃ Dbar : Finset (ZMod n), IsSuitableRepresentatives q n r₁ r₂ T Dstar Dbar := by
  classical
  let S₁ := Dstar.image (fun x ↦ (T x).1)
  obtain ⟨S₁bar, hS₁_sub, hS₁_cov, hS₁_ind⟩ := by
    simpa [isCyclotomicCosetRepresentatives_iff] using
      exists_isCyclotomicCosetRepresentatives hq₁ S₁
  obtain ⟨D₀, hD₀_sub, hD₀_cov, hD₀_ind⟩ := by
    simpa [isCyclotomicCosetRepresentatives_iff] using
      exists_isCyclotomicCosetRepresentatives hqn Dstar
  have hex_shift : ∀ w ∈ D₀,
      ∃ z ∈ ZMod.cyclotomicCoset n q w, (T z).1 ∈ S₁bar := fun w hw ↦ by
    obtain ⟨u₁, hu₁, hwu₁⟩ := hS₁_cov (T w).1 (Finset.mem_image_of_mem _ (hD₀_sub hw))
    have hu₁w : u₁ ∈ (ZMod.cyclotomicCoset n q w).image (fun z ↦ (T z).1) := by
      rw [image_fst_cyclotomicCoset_eq]
      exact (ZMod.mem_cyclotomicCoset_comm hq₁).mp hwu₁
    obtain ⟨z, hz, hzu₁⟩ := Finset.mem_image.mp hu₁w
    exact ⟨z, hz, hzu₁ ▸ hu₁⟩
  let f : ZMod n → ZMod n := fun w ↦
    if h : ∃ z ∈ ZMod.cyclotomicCoset n q w, (T z).1 ∈ S₁bar then h.choose else w
  have hf_mem : ∀ w ∈ D₀, f w ∈ ZMod.cyclotomicCoset n q w := fun w hw ↦ by
    simp only [f, hex_shift w hw, ↓reduceDIte]
    exact (hex_shift w hw).choose_spec.1
  have hf_fst : ∀ w ∈ D₀, (T (f w)).1 ∈ S₁bar := fun w hw ↦ by
    simp only [f, hex_shift w hw, ↓reduceDIte]
    exact (hex_shift w hw).choose_spec.2
  have hf_coset : ∀ w ∈ D₀, ZMod.cyclotomicCoset n q (f w) = ZMod.cyclotomicCoset n q w :=
    fun w hw ↦ ZMod.cyclotomicCoset_eq_of_mem hqn (hf_mem w hw)
  let Dbar := D₀.image f
  refine ⟨Dbar, ?_⟩
  rw [isSuitableRepresentatives_iff_isCyclotomicCosetRepresentatives_image_fst]
  simp only [isCyclotomicCosetRepresentatives_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    exact isCyclotomicCosetClosed_iff_cyclotomicCoset_subset.mp hDstar w (hD₀_sub hw)
      (hf_mem w hw)
  · intro x hx
    obtain ⟨w, hw, hxw⟩ := hD₀_cov x hx
    exact ⟨f w, Finset.mem_image_of_mem f hw, by rwa [hf_coset w hw]⟩
  · intro x hx y hy hxy
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hy
    rw [hf_coset w₂ hw₂] at hxy
    have hw₁₂ : w₁ ∈ ZMod.cyclotomicCoset n q w₂ := by
      rw [← ZMod.cyclotomicCoset_eq_iff_mem hqn] at hxy ⊢
      exact (hf_coset w₁ hw₁).symm.trans hxy
    rw [hD₀_ind w₁ hw₁ w₂ hw₂ hw₁₂]
  · intro u₁ hu₁
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    exact hS₁_sub (hf_fst w hw)
  · intro a₁ ha₁
    obtain ⟨u₁, hu₁, hau₁⟩ := hS₁_cov a₁ ha₁
    obtain ⟨x, hx, hxu₁⟩ := Finset.mem_image.mp (hS₁_sub hu₁)
    obtain ⟨w, hw, hxw⟩ := hD₀_cov x hx
    refine ⟨(T (f w)).1, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem f hw), ?_⟩
    have hxu_fw : u₁ = (T (f w)).1 := hS₁_ind u₁ hu₁ (T (f w)).1 (hf_fst w hw) (by
      rw [← hxu₁, ← image_fst_cyclotomicCoset_eq T (f w), hf_coset w hw]
      exact Finset.mem_image_of_mem _ hxw)
    rwa [← hxu_fw]
  · intro a₁ ha₁ b₁ hb₁ hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hy
    exact hS₁_ind (T (f w₁)).1 (hf_fst w₁ hw₁) (T (f w₂)).1 (hf_fst w₂ hw₂) hab

/-- The equivalence class $\mathcal{O}(u) = \{a \in \overline{D^*} \mid T_1(a) = T_1(u)\}$ of
$u \in \overline{D^*}$ under the congruence $a \equiv u \pmod{r_1}$. -/
def equivClassO (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (Dbar : Finset (ZMod n)) (u : ZMod n) :
    Finset (ZMod n) :=
  Dbar.filter (fun a ↦ (T a).1 = (T u).1)

/-- Defining equation for `equivClassO`. -/
theorem equivClassO_def (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (Dbar : Finset (ZMod n)) (u : ZMod n) :
    equivClassO T Dbar u = Dbar.filter (fun a ↦ (T a).1 = (T u).1) := by
  rw [equivClassO]

@[simp, grind =]
theorem mem_equivClassO_iff {T : ZMod n ≃+ ZMod r₁ × ZMod r₂} {Dbar : Finset (ZMod n)}
    {u a : ZMod n} :
    a ∈ equivClassO T Dbar u ↔ a ∈ Dbar ∧ (T a).1 = (T u).1 := by
  rw [equivClassO, Finset.mem_filter]

/-- Every $u \in \overline{D^*}$ belongs to its own equivalence class $\mathcal{O}(u)$. -/
theorem self_mem_equivClassO (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) {Dbar : Finset (ZMod n)}
    {u : ZMod n} (hu : u ∈ Dbar) : u ∈ equivClassO T Dbar u :=
  mem_equivClassO_iff.mpr ⟨hu, rfl⟩

/-- A subset $\mathcal{U} \subseteq \overline{D^*}$ is a complete set of representatives of the
equivalence relation $a \sim b \iff T_1(a) = T_1(b)$ on $\overline{D^*}$. -/
def IsEquivRepresentatives (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    (Dbar U : Finset (ZMod n)) : Prop :=
  U ⊆ Dbar ∧ (∀ a ∈ Dbar, ∃ u ∈ U, (T a).1 = (T u).1) ∧
    (∀ u ∈ U, ∀ v ∈ U, (T u).1 = (T v).1 → u = v)

/-- Defining equation for `IsEquivRepresentatives`. -/
theorem isEquivRepresentatives_def (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (Dbar U : Finset (ZMod n)) :
    IsEquivRepresentatives T Dbar U ↔
      U ⊆ Dbar ∧ (∀ a ∈ Dbar, ∃ u ∈ U, (T a).1 = (T u).1) ∧
        (∀ u ∈ U, ∀ v ∈ U, (T u).1 = (T v).1 → u = v) :=
  Iff.rfl

@[simp, grind =]
theorem isEquivRepresentatives_iff {T : ZMod n ≃+ ZMod r₁ × ZMod r₂}
    {Dbar U : Finset (ZMod n)} :
    IsEquivRepresentatives T Dbar U ↔
      U ⊆ Dbar ∧ (∀ a ∈ Dbar, ∃ u ∈ U, (T a).1 = (T u).1) ∧
        (∀ u ∈ U, ∀ v ∈ U, (T u).1 = (T v).1 → u = v) :=
  Iff.rfl

/-- Every finite subset $\overline{D^*} \subseteq \mathbb{Z}_n$ admits a complete set of
equivalence representatives $\mathcal{U} \subseteq \overline{D^*}$ under $T_1$. -/
theorem exists_isEquivRepresentatives (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    (Dbar : Finset (ZMod n)) :
    ∃ U : Finset (ZMod n), IsEquivRepresentatives T Dbar U :=
  exists_rel_representatives (fun a u ↦ (T a).1 = (T u).1) (fun _ ↦ rfl) Eq.symm Dbar

/-- For any $e \in \overline{D^*}$, there exists a unique $u \in \mathcal{U}$ such that
$T_1(u) = T_1(e)$. -/
theorem existsUnique_mem_U_fst_eq (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    {Dbar U : Finset (ZMod n)} (hU : IsEquivRepresentatives T Dbar U)
    {e : ZMod n} (he : e ∈ Dbar) :
    ∃! u : ZMod n, u ∈ U ∧ (T u).1 = (T e).1 := by
  obtain ⟨_, hcov, hind⟩ := hU
  obtain ⟨u, hu, heu⟩ := hcov e he
  exact ⟨u, ⟨hu, heu.symm⟩, fun v ⟨hv, hve⟩ ↦ hind v hv u hu (hve.trans heu)⟩

/-- If $e \in \mathcal{O}(u)$ (equivalently, $u \in \mathcal{U}$ is the representative of
$e \in \overline{D^*}$), then $C_{r_1}(T_1(e)) = C_{r_1}(T_1(u))$. -/
theorem cyclotomicCoset_fst_eq_of_mem_equivClassO (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    {Dbar : Finset (ZMod n)} {u e : ZMod n} (he : e ∈ equivClassO T Dbar u) :
    ZMod.cyclotomicCoset r₁ q (T e).1 = ZMod.cyclotomicCoset r₁ q (T u).1 := by
  rw [(mem_equivClassO_iff.mp he).2]

/-- The orbit multiplicity $M(u) = \frac{1}{|C_{r_1}(T_1(u))|} \sum_{v \in \mathcal{O}(u)}
|C_n(v)|$ associated with $u \in \overline{D^*}$. -/
def orbitMultiplicity (q n r₁ r₂ : ℕ) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    (Dbar : Finset (ZMod n)) (u : ZMod n) : ℕ :=
  (∑ v ∈ equivClassO T Dbar u, (ZMod.cyclotomicCoset n q v).card) /
    (ZMod.cyclotomicCoset r₁ q (T u).1).card

/-- Defining equation for `orbitMultiplicity`. -/
theorem orbitMultiplicity_def (q n r₁ r₂ : ℕ) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    (Dbar : Finset (ZMod n)) (u : ZMod n) :
    orbitMultiplicity q n r₁ r₂ T Dbar u =
      (∑ v ∈ equivClassO T Dbar u, (ZMod.cyclotomicCoset n q v).card) /
        (ZMod.cyclotomicCoset r₁ q (T u).1).card := by
  rw [orbitMultiplicity]

/-- For a $q$-cyclotomic-coset-closed set $D^* \subseteq \mathbb{Z}_n$ with suitable
representatives $\overline{D^*}$, the sum $\sum_{v \in \mathcal{O}(u)} |C_n(v)|$ equals
$|C_{r_1}(T_1(u))|$ times the cardinality of the vertical fiber
$\{T_2(z) \mid z \in D^*, T_1(z) = T_1(u)\}$. -/
theorem sum_card_cyclotomicCoset_equivClassO_eq [NeZero n] [NeZero r₁] [NeZero r₂]
    (hqn : Nat.Coprime q n) (hq₁ : Nat.Coprime q r₁) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    {Dstar Dbar : Finset (ZMod n)} (hDstar : IsCyclotomicCosetClosed q n Dstar)
    (hSuit : IsSuitableRepresentatives q n r₁ r₂ T Dstar Dbar) :
    ∀ u ∈ Dbar, ∑ v ∈ equivClassO T Dbar u, (ZMod.cyclotomicCoset n q v).card =
      (ZMod.cyclotomicCoset r₁ q (T u).1).card *
        ((Dstar.filter (fun z ↦ (T z).1 = (T u).1)).image (fun z ↦ (T z).2)).card := by
  classical
  have hSuit' :=
    (isSuitableRepresentatives_iff_isCyclotomicCosetRepresentatives_image_fst T Dstar Dbar).mp
      hSuit
  rw [isCyclotomicCosetRepresentatives_iff, isCyclotomicCosetRepresentatives_iff] at hSuit'
  obtain ⟨⟨hDbar_sub, hDbar_cov, hDbar_ind⟩, _, _, hFst_ind⟩ := hSuit'
  intro u hu
  let B : Finset (ZMod n) :=
    Dstar.filter (fun z ↦ (T z).1 ∈ ZMod.cyclotomicCoset r₁ q (T u).1)
  have hB_eq₁ : (equivClassO T Dbar u).biUnion (ZMod.cyclotomicCoset n q) = B := by
    ext z
    simp only [Finset.mem_biUnion, mem_equivClassO_iff, B, Finset.mem_filter]
    refine ⟨fun ⟨v, ⟨hv, hvu⟩, hzv⟩ ↦ ?_, fun ⟨hzD, hz_coset⟩ ↦ ?_⟩
    · refine ⟨isCyclotomicCosetClosed_iff_cyclotomicCoset_subset.mp hDstar v (hDbar_sub hv) hzv,
        ?_⟩
      rw [← hvu, ← image_fst_cyclotomicCoset_eq]
      exact Finset.mem_image_of_mem _ hzv
    · obtain ⟨v, hv, hzv⟩ := hDbar_cov z hzD
      refine ⟨v, ⟨hv, hFst_ind (T v).1 (Finset.mem_image_of_mem _ hv) (T u).1
        (Finset.mem_image_of_mem _ hu) ?_⟩, hzv⟩
      have hzv₁ : (T z).1 ∈ ZMod.cyclotomicCoset r₁ q (T v).1 := by
        rw [← image_fst_cyclotomicCoset_eq]
        exact Finset.mem_image_of_mem _ hzv
      rw [← ZMod.cyclotomicCoset_eq_iff_mem hq₁] at hz_coset hzv₁ ⊢
      exact hzv₁.symm.trans hz_coset
  have hB_card₁ : B.card = ∑ v ∈ equivClassO T Dbar u, (ZMod.cyclotomicCoset n q v).card := by
    rw [← hB_eq₁, Finset.card_biUnion]
    intro v₁ hv₁ v₂ hv₂ hvne
    refine Finset.disjoint_left.mpr fun z h₁ h₂ ↦ hvne ?_
    have heq := (ZMod.cyclotomicCoset_eq_or_disjoint hqn v₁ v₂).resolve_right
      (Finset.not_disjoint_iff.mpr ⟨z, h₁, h₂⟩)
    exact hDbar_ind v₁ (mem_equivClassO_iff.mp hv₁).1 v₂ (mem_equivClassO_iff.mp hv₂).1
      (heq ▸ ZMod.self_mem_cyclotomicCoset n q v₁)
  have hB_eq₂ :
      (ZMod.cyclotomicCoset r₁ q (T u).1).biUnion
        (fun a₁ ↦ Dstar.filter (fun z ↦ (T z).1 = a₁)) = B := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_filter, B]
    exact ⟨fun ⟨a₁, ha₁, hzD, hza₁⟩ ↦ ⟨hzD, hza₁ ▸ ha₁⟩,
      fun ⟨hzD, hzu⟩ ↦ ⟨(T z).1, hzu, hzD, rfl⟩⟩
  have hB_card₂ : B.card = ∑ a₁ ∈ ZMod.cyclotomicCoset r₁ q (T u).1,
      (Dstar.filter (fun z ↦ (T z).1 = a₁)).card := by
    rw [← hB_eq₂, Finset.card_biUnion]
    intro a₁ _ a₂ _ hne
    exact Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
      hne ((Finset.mem_filter.mp hz₁).2.symm.trans (Finset.mem_filter.mp hz₂).2)
  have hfiber_card : ∀ a₁ ∈ ZMod.cyclotomicCoset r₁ q (T u).1,
      (Dstar.filter (fun z ↦ (T z).1 = a₁)).card =
        (Dstar.filter (fun z ↦ (T z).1 = (T u).1)).card := fun a₁ ha₁ ↦ by
    obtain ⟨i, hi⟩ := ZMod.mem_cyclotomicCoset.mp ha₁
    subst hi
    obtain ⟨j, hjn, hj₁⟩ := exists_joint_pow_mul_eq_one_of_coprime hqn hq₁ i
    symm
    refine Finset.card_bij (fun z _ ↦ z * (q : ZMod n) ^ i) (fun z hz ↦ ?_)
      (fun z₁ _ z₂ _ h ↦ ?_) (fun w hw ↦ ?_)
    · obtain ⟨hzD, hzu⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨isCyclotomicCosetClosed_iff_cyclotomicCoset_subset.mp hDstar z
        hzD (ZMod.mul_pow_mem_cyclotomicCoset (ZMod.self_mem_cyclotomicCoset n q z) i), ?_⟩
      rw [congrArg Prod.fst (addEquiv_mul_natCast_pow T z q i), hzu]
    · have hmul : (z₁ * (q : ZMod n) ^ i) * (q : ZMod n) ^ j =
          (z₂ * (q : ZMod n) ^ i) * (q : ZMod n) ^ j := congrArg (· * (q : ZMod n) ^ j) h
      rwa [mul_assoc, mul_assoc, hjn, mul_one, mul_one] at hmul
    · obtain ⟨hwD, hwa⟩ := Finset.mem_filter.mp hw
      refine ⟨w * (q : ZMod n) ^ j, Finset.mem_filter.mpr
        ⟨isCyclotomicCosetClosed_iff_cyclotomicCoset_subset.mp hDstar w hwD
          (ZMod.mul_pow_mem_cyclotomicCoset (ZMod.self_mem_cyclotomicCoset n q w) j), ?_⟩, ?_⟩
      · rw [congrArg Prod.fst (addEquiv_mul_natCast_pow T w q j), hwa, mul_assoc, hj₁, mul_one]
      · rw [mul_assoc, mul_comm ((q : ZMod n) ^ j), hjn, mul_one]
  have himg_card :
      ((Dstar.filter (fun z ↦ (T z).1 = (T u).1)).image (fun z ↦ (T z).2)).card =
        (Dstar.filter (fun z ↦ (T z).1 = (T u).1)).card :=
    Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ h₂ ↦ T.injective
      (Prod.ext ((Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm) h₂)
  rw [← hB_card₁, hB_card₂, Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul,
    himg_card]

/-- The cardinality of the vertical fiber $\{T_2(z) \mid z \in D^*, T_1(z) = T_1(u)\}$ equals the
orbit multiplicity $M(u)$, and $|C_{r_1}(T_1(u))| \cdot M(u) = \sum_{v \in \mathcal{O}(u)}
|C_n(v)|$. -/
theorem card_fiber_eq_orbitMultiplicity [NeZero n] [NeZero r₁] [NeZero r₂]
    (hqn : Nat.Coprime q n) (hq₁ : Nat.Coprime q r₁) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    {Dstar Dbar : Finset (ZMod n)} (hDstar : IsCyclotomicCosetClosed q n Dstar)
    (hSuit : IsSuitableRepresentatives q n r₁ r₂ T Dstar Dbar)
    {u : ZMod n} (hu : u ∈ Dbar) :
    ((Dstar.filter (fun z ↦ (T z).1 = (T u).1)).image (fun z ↦ (T z).2)).card =
        orbitMultiplicity q n r₁ r₂ T Dbar u ∧
      (ZMod.cyclotomicCoset r₁ q (T u).1).card * orbitMultiplicity q n r₁ r₂ T Dbar u =
        ∑ v ∈ equivClassO T Dbar u, (ZMod.cyclotomicCoset n q v).card := by
  have hsum := sum_card_cyclotomicCoset_equivClassO_eq hqn hq₁ T hDstar hSuit u hu
  have hpos : 0 < (ZMod.cyclotomicCoset r₁ q (T u).1).card :=
    (ZMod.cyclotomicCoset_nonempty r₁ q (T u).1).card_pos
  have hcard : ((Dstar.filter (fun z ↦ (T z).1 = (T u).1)).image (fun z ↦ (T z).2)).card =
      orbitMultiplicity q n r₁ r₂ T Dbar u := by
    rw [orbitMultiplicity_def, hsum, Nat.mul_div_cancel_left _ hpos]
  exact ⟨hcard, by rw [← hcard, ← hsum]⟩

/-- For every $u \in \overline{D^*}$, the orbit multiplicity $M(u)$ is at most $r_2$. -/
theorem orbitMultiplicity_le [NeZero n] [NeZero r₁] [NeZero r₂]
    (hqn : Nat.Coprime q n) (hq₁ : Nat.Coprime q r₁) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    {Dstar Dbar : Finset (ZMod n)} (hDstar : IsCyclotomicCosetClosed q n Dstar)
    (hSuit : IsSuitableRepresentatives q n r₁ r₂ T Dstar Dbar)
    {u : ZMod n} (hu : u ∈ Dbar) : orbitMultiplicity q n r₁ r₂ T Dbar u ≤ r₂ := by
  rw [← (card_fiber_eq_orbitMultiplicity hqn hq₁ T hDstar hSuit hu).1]
  simpa using Finset.card_le_univ
    ((Dstar.filter (fun z ↦ (T z).1 = (T u).1)).image (fun z ↦ (T z).2))

end SuitableRepresentatives

/-! ### 2. Check-position diagram $\Gamma(\mathcal{C})$ and vanishing theorem -/

section AbelianCheckPositions

variable {F E : Type*} {q n r r₁ r₂ : ℕ}

/-- The cumulative width $g(f) = \sum_{u \in \mathcal{U},\, M(u) \ge f} |C_{r_1}(T_1(u))|$ at
multiplicity threshold $f \in \mathbb{N}$. -/
def cumulativeWidth (q n r₁ r₂ : ℕ) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    (Dbar U : Finset (ZMod n)) (f : ℕ) : ℕ :=
  ∑ u ∈ U.filter (fun u ↦ f ≤ orbitMultiplicity q n r₁ r₂ T Dbar u),
    (ZMod.cyclotomicCoset r₁ q (T u).1).card

/-- Defining equation for `cumulativeWidth`. -/
theorem cumulativeWidth_def (q n r₁ r₂ : ℕ) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    (Dbar U : Finset (ZMod n)) (f : ℕ) :
    cumulativeWidth q n r₁ r₂ T Dbar U f =
      ∑ u ∈ U.filter (fun u ↦ f ≤ orbitMultiplicity q n r₁ r₂ T Dbar u),
        (ZMod.cyclotomicCoset r₁ q (T u).1).card := by
  rw [cumulativeWidth]

/-- `cumulativeWidth` is antitone in the multiplicity threshold $f$. -/
theorem cumulativeWidth_antitone (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    (Dbar U : Finset (ZMod n)) {f₁ f₂ : ℕ} (hf : f₁ ≤ f₂) :
    cumulativeWidth q n r₁ r₂ T Dbar U f₂ ≤ cumulativeWidth q n r₁ r₂ T Dbar U f₁ := by
  rw [cumulativeWidth_def, cumulativeWidth_def]
  exact Finset.sum_le_sum_of_subset fun _ hu ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hf.trans (Finset.mem_filter.mp hu).2⟩

/-- The finite set of positive orbit multiplicity values
$\{M(u) \mid u \in \mathcal{U}, M(u) > 0\}$. -/
def multiplicityLevelSet (q n r₁ r₂ : ℕ) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    (Dbar U : Finset (ZMod n)) : Finset ℕ :=
  (U.image (orbitMultiplicity q n r₁ r₂ T Dbar)).filter (0 < ·)

/-- Defining equation for `multiplicityLevelSet`. -/
theorem multiplicityLevelSet_def (q n r₁ r₂ : ℕ) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    (Dbar U : Finset (ZMod n)) :
    multiplicityLevelSet q n r₁ r₂ T Dbar U =
      (U.image (orbitMultiplicity q n r₁ r₂ T Dbar)).filter (0 < ·) := by
  rw [multiplicityLevelSet]

/-- The strictly decreasing list $f_1 > f_2 > \dots > f_s > 0$ of distinct positive orbit
multiplicities $\{M(u) \mid u \in \mathcal{U}\}$. -/
noncomputable def multiplicityLevels (q n r₁ r₂ : ℕ) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    (Dbar U : Finset (ZMod n)) : List ℕ :=
  (multiplicityLevelSet q n r₁ r₂ T Dbar U).sort (· ≥ ·)

/-- Defining equation for `multiplicityLevels`. -/
theorem multiplicityLevels_def (q n r₁ r₂ : ℕ) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    (Dbar U : Finset (ZMod n)) :
    multiplicityLevels q n r₁ r₂ T Dbar U =
      (multiplicityLevelSet q n r₁ r₂ T Dbar U).sort (· ≥ ·) := by
  rw [multiplicityLevels]

/-- Membership in `multiplicityLevels` coincides with membership in `multiplicityLevelSet`. -/
@[simp]
theorem mem_multiplicityLevels_iff {T : ZMod n ≃+ ZMod r₁ × ZMod r₂}
    {Dbar U : Finset (ZMod n)} {f : ℕ} :
    f ∈ multiplicityLevels q n r₁ r₂ T Dbar U ↔
      f ∈ multiplicityLevelSet q n r₁ r₂ T Dbar U := by
  rw [multiplicityLevels_def, Finset.mem_sort]

/-- Every entry of `multiplicityLevels` is strictly positive. -/
theorem pos_of_mem_multiplicityLevels {T : ZMod n ≃+ ZMod r₁ × ZMod r₂}
    {Dbar U : Finset (ZMod n)} {f : ℕ}
    (hf : f ∈ multiplicityLevels q n r₁ r₂ T Dbar U) : 0 < f := by
  rw [mem_multiplicityLevels_iff, multiplicityLevelSet_def, Finset.mem_filter] at hf
  exact hf.2

/-- `multiplicityLevels` is strictly decreasing: $f_1 > f_2 > \dots > f_s$. -/
theorem multiplicityLevels_pairwise_gt (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    (Dbar U : Finset (ZMod n)) :
    (multiplicityLevels q n r₁ r₂ T Dbar U).Pairwise (· > ·) := by
  rw [multiplicityLevels_def]
  have hge : (multiplicityLevelSet q n r₁ r₂ T Dbar U).sort (· ≥ ·) |>.Pairwise (· ≥ ·) :=
    Finset.pairwise_sort _ (· ≥ ·)
  have hnd : ((multiplicityLevelSet q n r₁ r₂ T Dbar U).sort (· ≥ ·)).Nodup :=
    Finset.sort_nodup _ _
  exact (hge.and hnd).imp fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle (Ne.symm hne)

/-- The set of check positions $\Gamma(\mathcal{C}) \subseteq \mathbb{Z}_{r_1} \times
\mathbb{Z}_{r_2}$ for the two-dimensional abelian code $\mathcal{C}$ constructed from
$(\overline{D^*}, \mathcal{U})$. -/
def abelianCheckPositions (q n r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂]
    (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (Dbar U : Finset (ZMod n)) :
    Finset (ZMod r₁ × ZMod r₂) :=
  Finset.univ.filter (fun i : ZMod r₁ × ZMod r₂ ↦
    ∃ u ∈ U, i.2.val < orbitMultiplicity q n r₁ r₂ T Dbar u ∧
      i.1.val < cumulativeWidth q n r₁ r₂ T Dbar U (orbitMultiplicity q n r₁ r₂ T Dbar u))

/-- Defining equation for `abelianCheckPositions`. -/
theorem abelianCheckPositions_def (q n r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂]
    (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (Dbar U : Finset (ZMod n)) :
    abelianCheckPositions q n r₁ r₂ T Dbar U =
      Finset.univ.filter (fun i : ZMod r₁ × ZMod r₂ ↦
        ∃ u ∈ U, i.2.val < orbitMultiplicity q n r₁ r₂ T Dbar u ∧
          i.1.val < cumulativeWidth q n r₁ r₂ T Dbar U (orbitMultiplicity q n r₁ r₂ T Dbar u)) := by
  rw [abelianCheckPositions]

@[simp, grind =]
theorem mem_abelianCheckPositions_iff [NeZero r₁] [NeZero r₂]
    {T : ZMod n ≃+ ZMod r₁ × ZMod r₂} {Dbar U : Finset (ZMod n)} {i : ZMod r₁ × ZMod r₂} :
    i ∈ abelianCheckPositions q n r₁ r₂ T Dbar U ↔
      ∃ u ∈ U, i.2.val < orbitMultiplicity q n r₁ r₂ T Dbar u ∧
        i.1.val < cumulativeWidth q n r₁ r₂ T Dbar U (orbitMultiplicity q n r₁ r₂ T Dbar u) := by
  rw [abelianCheckPositions_def, Finset.mem_filter]
  simp

/-- Horizontal-slice characterization of $\Gamma(\mathcal{C})$: $(i_1, i_2) \in
\Gamma(\mathcal{C})$ if and only if $i_1 < \sum_{u \in \mathcal{U},\, M(u) > i_2}
|C_{r_1}(T_1(u))|$. -/
theorem mem_abelianCheckPositions_iff_lt_sum_filter [NeZero r₁] [NeZero r₂]
    (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (Dbar U : Finset (ZMod n)) (i : ZMod r₁ × ZMod r₂) :
    i ∈ abelianCheckPositions q n r₁ r₂ T Dbar U ↔
      i.1.val < ∑ u ∈ U.filter (fun u ↦ i.2.val < orbitMultiplicity q n r₁ r₂ T Dbar u),
        (ZMod.cyclotomicCoset r₁ q (T u).1).card := by
  rw [mem_abelianCheckPositions_iff]
  refine ⟨fun ⟨u, _, hi₂, hi₁⟩ ↦
      lt_of_lt_of_le hi₁ (Finset.sum_le_sum_of_subset fun v hv ↦ ?_), fun hlt ↦ ?_⟩
  · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
      lt_of_lt_of_le hi₂ (Finset.mem_filter.mp hv).2⟩
  · let U' := U.filter (fun u ↦ i.2.val < orbitMultiplicity q n r₁ r₂ T Dbar u)
    have hne : U'.Nonempty := Finset.nonempty_of_ne_empty fun he ↦ by simp [U', he] at hlt
    obtain ⟨u, hu', hmin⟩ := Finset.exists_min_image U' (orbitMultiplicity q n r₁ r₂ T Dbar) hne
    obtain ⟨huU, hi₂⟩ := Finset.mem_filter.mp hu'
    refine ⟨u, huU, hi₂, ?_⟩
    have heq : U.filter (fun v ↦
        orbitMultiplicity q n r₁ r₂ T Dbar u ≤ orbitMultiplicity q n r₁ r₂ T Dbar v) = U' := by
      ext v
      simp only [Finset.mem_filter, U']
      exact ⟨fun ⟨hvU, huv⟩ ↦ ⟨hvU, lt_of_lt_of_le hi₂ huv⟩,
        fun ⟨hvU, hv₂⟩ ↦ ⟨hvU, hmin v (Finset.mem_filter.mpr ⟨hvU, hv₂⟩)⟩⟩
    rwa [cumulativeWidth_def, heq]

/-- Step-sequence characterization of $\Gamma(\mathcal{C})$ matching the descending levels
$f_1 > \dots > f_s > 0 = f_{s+1}$ and widths $g_j = g(f_j)$. -/
theorem mem_abelianCheckPositions_iff_exists_level [NeZero r₁] [NeZero r₂]
    (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (Dbar U : Finset (ZMod n)) (i : ZMod r₁ × ZMod r₂) :
    i ∈ abelianCheckPositions q n r₁ r₂ T Dbar U ↔
      ∃ f ∈ multiplicityLevelSet q n r₁ r₂ T Dbar U,
        (∀ f' ∈ multiplicityLevelSet q n r₁ r₂ T Dbar U, f' < f → f' ≤ i.2.val) ∧
          i.2.val < f ∧ i.1.val < cumulativeWidth q n r₁ r₂ T Dbar U f := by
  rw [mem_abelianCheckPositions_iff]
  refine ⟨fun ⟨u, hu, hi₂, hi₁⟩ ↦ ?_, fun ⟨f, hf, _, hi₂, hi₁⟩ ↦ ?_⟩
  · let S := (multiplicityLevelSet q n r₁ r₂ T Dbar U).filter (fun f ↦ i.2.val < f)
    have huS : orbitMultiplicity q n r₁ r₂ T Dbar u ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hu, Nat.zero_le _ |>.trans_lt hi₂⟩, hi₂⟩
    let f := S.min' ⟨_, huS⟩
    obtain ⟨hfL, hfi₂⟩ := Finset.mem_filter.mp (Finset.min'_mem S ⟨_, huS⟩)
    refine ⟨f, hfL, fun f' hf'L hlt ↦ not_lt.mp fun hgt ↦ ?_, hfi₂, lt_of_lt_of_le hi₁
      (cumulativeWidth_antitone T Dbar U (Finset.min'_le S _ huS))⟩
    exact not_lt_of_ge (Finset.min'_le S f' (Finset.mem_filter.mpr ⟨hf'L, hgt⟩)) hlt
  · rw [multiplicityLevelSet_def] at hf
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hf).1
    exact ⟨u, hu, hi₂, hi₁⟩

/-- Indexed characterization of $\Gamma(\mathcal{C})$ directly via the strictly decreasing list
`L = multiplicityLevels q n r₁ r₂ T Dbar U`:
$(i_1, i_2) \in \Gamma(\mathcal{C})$ if and only if there exists $j$ such that
$f_{j+1} \le i_2 < f_j$ (with $f_{s+1} = 0$) and $i_1 < g(f_j)$. -/
theorem mem_abelianCheckPositions_iff_multiplicityLevels [NeZero r₁] [NeZero r₂]
    (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (Dbar U : Finset (ZMod n)) (i : ZMod r₁ × ZMod r₂) :
    i ∈ abelianCheckPositions q n r₁ r₂ T Dbar U ↔
      ∃ j : Fin (multiplicityLevels q n r₁ r₂ T Dbar U).length,
        (if h : j.1 + 1 < (multiplicityLevels q n r₁ r₂ T Dbar U).length then
            (multiplicityLevels q n r₁ r₂ T Dbar U)[j.1 + 1]
          else 0) ≤ i.2.val ∧
          i.2.val < (multiplicityLevels q n r₁ r₂ T Dbar U)[j.1] ∧
          i.1.val < cumulativeWidth q n r₁ r₂ T Dbar U
            (multiplicityLevels q n r₁ r₂ T Dbar U)[j.1] := by
  let L := multiplicityLevels q n r₁ r₂ T Dbar U
  have hpair : L.Pairwise (· > ·) := multiplicityLevels_pairwise_gt T Dbar U
  have hanti : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length), a < b → L[b] < L[a] :=
    fun ha hb hab ↦ (List.pairwise_iff_getElem.mp hpair) _ _ ha hb hab
  have hanti_le : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length), a ≤ b → L[b] ≤ L[a] :=
    fun ha hb hab ↦ by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (hanti ha hb hlt).le
  rw [mem_abelianCheckPositions_iff_exists_level]
  constructor
  · rintro ⟨f, hfS, hmin, hi₂, hi₁⟩
    have hfL : f ∈ L := mem_multiplicityLevels_iff.mpr hfS
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfL
    refine ⟨⟨j, hj⟩, ?_, hi₂, hi₁⟩
    split_ifs with hj1
    · exact hmin _ (mem_multiplicityLevels_iff.mp (List.getElem_mem hj1))
        (hanti hj hj1 (Nat.lt_succ_self j))
    · exact Nat.zero_le _
  · rintro ⟨j, hlow, hi₂, hi₁⟩
    refine ⟨L[j.1], mem_multiplicityLevels_iff.mp (List.getElem_mem j.isLt),
      fun f' hf'S hlt ↦ ?_, hi₂, hi₁⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (mem_multiplicityLevels_iff.mpr hf'S)
    have hjk : j.1 < k := by
      by_contra! hkj
      exact not_lt_of_ge (hanti_le hk j.isLt hkj) hlt
    have hk' : k < L.length := hk
    have hj1 : j.1 + 1 < L.length := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjk) hk'
    split_ifs at hlow with h'
    · exact (hanti_le hj1 hk hjk).trans hlow
    · exact absurd hj1 h'

private lemma disjoint_cyclotomicCoset_fst_of_mem_U [NeZero n] [NeZero r₁] [NeZero r₂]
    (hq₁ : Nat.Coprime q r₁) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    {Dstar Dbar U : Finset (ZMod n)}
    (hSuit : IsSuitableRepresentatives q n r₁ r₂ T Dstar Dbar)
    (hU : IsEquivRepresentatives T Dbar U) {u v : ZMod n}
    (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v) :
    Disjoint (ZMod.cyclotomicCoset r₁ q (T u).1) (ZMod.cyclotomicCoset r₁ q (T v).1) := by
  have hSuit' :=
    (isSuitableRepresentatives_iff_isCyclotomicCosetRepresentatives_image_fst T Dstar Dbar).mp
      hSuit
  simp only [isCyclotomicCosetRepresentatives_iff] at hSuit'
  obtain ⟨_, _, _, hFst_ind⟩ := hSuit'
  obtain ⟨hU_sub, _, hU_ind⟩ := hU
  refine Finset.disjoint_left.mpr fun z h₁ h₂ ↦ huv ?_
  have heq := (ZMod.cyclotomicCoset_eq_or_disjoint hq₁ (T u).1 (T v).1).resolve_right
    (Finset.not_disjoint_iff.mpr ⟨z, h₁, h₂⟩)
  exact hU_ind u hu v hv (hFst_ind (T u).1 (Finset.mem_image_of_mem _ (hU_sub hu)) (T v).1
    (Finset.mem_image_of_mem _ (hU_sub hv)) (heq ▸ ZMod.self_mem_cyclotomicCoset r₁ q (T u).1))

private lemma sum_card_cyclotomicCoset_fst_le_of_subset_U [NeZero n] [NeZero r₁] [NeZero r₂]
    (hq₁ : Nat.Coprime q r₁) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    {Dstar Dbar U V : Finset (ZMod n)}
    (hSuit : IsSuitableRepresentatives q n r₁ r₂ T Dstar Dbar)
    (hU : IsEquivRepresentatives T Dbar U) (hV : V ⊆ U) :
    ∑ u ∈ V, (ZMod.cyclotomicCoset r₁ q (T u).1).card ≤ r₁ := by
  classical
  have hcard : (V.biUnion (fun u ↦ ZMod.cyclotomicCoset r₁ q (T u).1)).card =
      ∑ u ∈ V, (ZMod.cyclotomicCoset r₁ q (T u).1).card :=
    Finset.card_biUnion fun u hu v hv huv ↦
      disjoint_cyclotomicCoset_fst_of_mem_U hq₁ T hSuit hU (hV hu) (hV hv) huv
  rw [← hcard]
  simpa using Finset.card_le_univ (V.biUnion (fun u ↦ ZMod.cyclotomicCoset r₁ q (T u).1))

/-- The cardinality of $\Gamma(\mathcal{C})$ equals $|D^*|$. -/
theorem card_abelianCheckPositions [NeZero n] [NeZero r₁] [NeZero r₂]
    (hqn : Nat.Coprime q n) (hq₁ : Nat.Coprime q r₁) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    {Dstar Dbar U : Finset (ZMod n)} (hDstar : IsCyclotomicCosetClosed q n Dstar)
    (hSuit : IsSuitableRepresentatives q n r₁ r₂ T Dstar Dbar)
    (hU : IsEquivRepresentatives T Dbar U) :
    (abelianCheckPositions q n r₁ r₂ T Dbar U).card = Dstar.card := by
  classical
  have hSuit' :=
    (isSuitableRepresentatives_iff_isCyclotomicCosetRepresentatives_image_fst T Dstar Dbar).mp
      hSuit
  simp only [isCyclotomicCosetRepresentatives_iff] at hSuit'
  obtain ⟨⟨hDbar_sub, hDbar_cov, hDbar_ind⟩, _⟩ := hSuit'
  obtain ⟨hU_sub, hU_cov, hU_ind⟩ := hU
  have hslice : ∀ i₂ : ZMod r₂,
      (Finset.univ.filter (fun i₁ : ZMod r₁ ↦
          (i₁, i₂) ∈ abelianCheckPositions q n r₁ r₂ T Dbar U)).card =
        ∑ u ∈ U.filter (fun u ↦ i₂.val < orbitMultiplicity q n r₁ r₂ T Dbar u),
          (ZMod.cyclotomicCoset r₁ q (T u).1).card := fun i₂ ↦ by
    simp_rw [mem_abelianCheckPositions_iff_lt_sum_filter]
    exact card_filter_val_lt (sum_card_cyclotomicCoset_fst_le_of_subset_U hq₁ T hSuit
      ⟨hU_sub, hU_cov, hU_ind⟩ (Finset.filter_subset _ U))
  have hsum₁ : (abelianCheckPositions q n r₁ r₂ T Dbar U).card =
      ∑ i₂ : ZMod r₂,
        ∑ u ∈ U.filter (fun u ↦ i₂.val < orbitMultiplicity q n r₁ r₂ T Dbar u),
          (ZMod.cyclotomicCoset r₁ q (T u).1).card := by
    rw [abelianCheckPositions_def, Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [← hslice i₂, Finset.card_filter]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    simp only [mem_abelianCheckPositions_iff]
  have hsum₂ : (∑ i₂ : ZMod r₂,
        ∑ u ∈ U.filter (fun u ↦ i₂.val < orbitMultiplicity q n r₁ r₂ T Dbar u),
          (ZMod.cyclotomicCoset r₁ q (T u).1).card) =
      ∑ u ∈ U, ∑ v ∈ equivClassO T Dbar u, (ZMod.cyclotomicCoset n q v).card := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hite : ∀ i₂ : ZMod r₂,
        (if i₂.val < orbitMultiplicity q n r₁ r₂ T Dbar u then
            (ZMod.cyclotomicCoset r₁ q (T u).1).card else 0) =
          (if i₂.val < orbitMultiplicity q n r₁ r₂ T Dbar u then 1 else 0) *
            (ZMod.cyclotomicCoset r₁ q (T u).1).card := fun _ ↦ by
      split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_mul, ← Finset.card_filter]
    rw [card_filter_val_lt (orbitMultiplicity_le hqn hq₁ T hDstar hSuit (hU_sub hu)), mul_comm,
      (card_fiber_eq_orbitMultiplicity hqn hq₁ T hDstar hSuit (hU_sub hu)).2]
  have hU_biUnion : U.biUnion (equivClassO T Dbar) = Dbar := by
    ext v
    simp only [Finset.mem_biUnion, mem_equivClassO_iff]
    exact ⟨fun ⟨_, _, hvD, _⟩ ↦ hvD, fun hvD ↦ by
      obtain ⟨u, hu, hvu⟩ := hU_cov v hvD
      exact ⟨u, hu, hvD, hvu⟩⟩
  have hsum₃ : (∑ u ∈ U, ∑ v ∈ equivClassO T Dbar u, (ZMod.cyclotomicCoset n q v).card) =
      ∑ v ∈ Dbar, (ZMod.cyclotomicCoset n q v).card := by
    conv_rhs => rw [← hU_biUnion]
    rw [Finset.sum_biUnion]
    intro u₁ hu₁ u₂ hu₂ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_
    exact hU_ind u₁ hu₁ u₂ hu₂
      ((mem_equivClassO_iff.mp hv₁).2.symm.trans (mem_equivClassO_iff.mp hv₂).2)
  have hDbar_biUnion : Dbar.biUnion (ZMod.cyclotomicCoset n q) = Dstar := by
    ext z
    simp only [Finset.mem_biUnion]
    exact ⟨fun ⟨v, hv, hzv⟩ ↦
        isCyclotomicCosetClosed_iff_cyclotomicCoset_subset.mp hDstar v (hDbar_sub hv) hzv,
      fun hz ↦ hDbar_cov z hz⟩
  have hsum₄ : (∑ v ∈ Dbar, (ZMod.cyclotomicCoset n q v).card) = Dstar.card := by
    rw [← hDbar_biUnion, Finset.card_biUnion]
    intro v₁ hv₁ v₂ hv₂ hne
    refine Finset.disjoint_left.mpr fun z h₁ h₂ ↦ hne ?_
    have heq := (ZMod.cyclotomicCoset_eq_or_disjoint hqn v₁ v₂).resolve_right
      (Finset.not_disjoint_iff.mpr ⟨z, h₁, h₂⟩)
    exact hDbar_ind v₁ hv₁ v₂ hv₂ (heq ▸ ZMod.self_mem_cyclotomicCoset n q v₁)
  rw [hsum₁, hsum₂, hsum₃, hsum₄]

/-- If a codeword of the abelian code with defining set $T(D^*)$ vanishes outside
`abelianCheckPositions q n r₁ r₂ T Dbar U`, then it is identically zero. -/
theorem eq_zero_of_mem_abelianCodeOfDefiningSet_of_notMem_abelianCheckPositions
    [Field F] [Fintype F] [Field E] [Algebra F E] [NeZero n] [NeZero r₁] [NeZero r₂]
    (hqn : Nat.Coprime (Fintype.card F) n) (hq₁ : Nat.Coprime (Fintype.card F) r₁)
    (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) {β₁ β₂ : E}
    (hβ₁ : IsPrimitiveRoot β₁ r₁) (hβ₂ : IsPrimitiveRoot β₂ r₂)
    {Dstar Dbar U : Finset (ZMod n)} (hDstar : IsCyclotomicCosetClosed (Fintype.card F) n Dstar)
    (hSuit : IsSuitableRepresentatives (Fintype.card F) n r₁ r₂ T Dstar Dbar)
    (hU : IsEquivRepresentatives T Dbar U) {P : ZMod r₁ × ZMod r₂ → F}
    (hP : P ∈ abelianCodeOfDefiningSet F β₁ β₂ (Dstar.map T.toEquiv.toEmbedding))
    (hP_supp : ∀ x ∉ abelianCheckPositions (Fintype.card F) n r₁ r₂ T Dbar U, P x = 0) :
    P = 0 := by
  classical
  let q := Fintype.card F
  let p : ZMod r₂ → F[X] := fun i₂ ↦ zmodWordToPoly (fun i₁ : ZMod r₁ ↦ P (i₁, i₂))
  let Q : ZMod r₁ → E[X] :=
    fun a₁ ↦ zmodWordToPoly (fun i₂ : ZMod r₂ ↦ aeval (β₁ ^ a₁.val) (p i₂))
  have hQ_eval : ∀ a₁ : ZMod r₁, ∀ a₂ : ZMod r₂,
      aeval (β₂ ^ a₂.val) (Q a₁) = evalAbelianWord (β₁ ^ a₁.val) (β₂ ^ a₂.val) P :=
    fun a₁ a₂ ↦ by
    rw [aeval_zmodWordToPoly, evalCyclicWord_def, evalAbelianWord_def, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Algebra.algebraMap_self, RingHom.id_apply, aeval_zmodWordToPoly, evalCyclicWord_def,
      Finset.sum_mul]
  have hp_zero : ∀ d : ℕ, ∀ i₂ : ZMod r₂, r₂ - i₂.val = d → p i₂ = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i₂ hd
      have h_above : ∀ j : ZMod r₂, i₂.val < j.val → p j = 0 := fun j hj ↦
        ih (r₂ - j.val) (by have := j.val_lt; omega) j rfl
      have h_root_u : ∀ u ∈ U, i₂.val < orbitMultiplicity q n r₁ r₂ T Dbar u →
          aeval (β₁ ^ (T u).1.val) (p i₂) = 0 := fun u hu hi₂ ↦ by
        let M := orbitMultiplicity q n r₁ r₂ T Dbar u
        have hQ_deg : (Q (T u).1).degree < (M : WithBot ℕ) :=
          degree_zmodWordToPoly_lt_of_forall_ge_eq_zero fun j hj ↦ by
            rw [h_above j (lt_of_lt_of_le hi₂ hj), map_zero]
        let Fu : Finset (ZMod r₂) :=
          (Dstar.filter (fun z ↦ (T z).1 = (T u).1)).image (fun z ↦ (T z).2)
        have hFu_card : Fu.card = M :=
          (card_fiber_eq_orbitMultiplicity hqn hq₁ T hDstar hSuit (hU.1 hu)).1
        rw [← hFu_card] at hQ_deg
        have hinj₂ : Set.InjOn (fun a₂ : ZMod r₂ ↦ β₂ ^ a₂.val) (Fu : Set (ZMod r₂)) :=
          fun a _ b _ hab ↦ ZMod.val_injective r₂ (hβ₂.pow_inj a.val_lt b.val_lt hab)
        have hQ0 : Q (T u).1 = 0 := eq_zero_of_degree_lt_card_of_aeval_eq_zero Fu
          (fun a₂ ↦ β₂ ^ a₂.val) hinj₂ hQ_deg fun a₂ ha₂ ↦ by
            rw [hQ_eval]
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha₂
            obtain ⟨hzD, hzu⟩ := Finset.mem_filter.mp hz
            rw [← hzu]
            exact (mem_abelianCodeOfDefiningSet_iff.mp hP) (T z) (Finset.mem_map.mpr ⟨z, hzD, rfl⟩)
        have hcoeff := congrArg (fun f : E[X] ↦ f.coeff i₂.val) hQ0
        rwa [coeff_zmodWordToPoly_val, coeff_zero] at hcoeff
      have h_root_coset : ∀ u ∈ U, i₂.val < orbitMultiplicity q n r₁ r₂ T Dbar u →
          ∀ a₁ ∈ ZMod.cyclotomicCoset r₁ q (T u).1,
            aeval (β₁ ^ a₁.val) (p i₂) = 0 := fun u hu hi₂ a₁ ha₁ ↦ by
        obtain ⟨k, rfl⟩ := ZMod.mem_cyclotomicCoset.mp ha₁
        clear ha₁
        induction k with
        | zero => simpa using h_root_u u hu hi₂
        | succ k ihk =>
          rw [pow_succ, ← mul_assoc, ← pow_val_pow_eq_pow_val_mul_natCast hβ₁.pow_eq_one _ q,
            aeval_pow_card_eq, ihk, zero_pow Fintype.card_ne_zero]
      let U' := U.filter (fun u ↦ i₂.val < orbitMultiplicity q n r₁ r₂ T Dbar u)
      let R := U'.biUnion (fun u ↦ ZMod.cyclotomicCoset r₁ q (T u).1)
      have hR_card : R.card = ∑ u ∈ U', (ZMod.cyclotomicCoset r₁ q (T u).1).card :=
        Finset.card_biUnion fun u₁ hu₁ u₂ hu₂ hne ↦ disjoint_cyclotomicCoset_fst_of_mem_U hq₁ T
          hSuit hU (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1 hne
      have hp_deg : (p i₂).degree < (R.card : WithBot ℕ) :=
        degree_zmodWordToPoly_lt_of_forall_ge_eq_zero fun i₁ hi₁ ↦ hP_supp (i₁, i₂) fun hmem ↦
          not_lt_of_ge (hR_card ▸ hi₁)
            ((mem_abelianCheckPositions_iff_lt_sum_filter T Dbar U (i₁, i₂)).mp hmem)
      have hinj₁ : Set.InjOn (fun a₁ : ZMod r₁ ↦ β₁ ^ a₁.val) (R : Set (ZMod r₁)) :=
        fun a _ b _ hab ↦ ZMod.val_injective r₁ (hβ₁.pow_inj a.val_lt b.val_lt hab)
      exact eq_zero_of_degree_lt_card_of_aeval_eq_zero R (fun a₁ ↦ β₁ ^ a₁.val) hinj₁ hp_deg
        fun a₁ ha₁ ↦ by
          obtain ⟨u, hu', ha₁u⟩ := Finset.mem_biUnion.mp ha₁
          obtain ⟨huU, hi₂u⟩ := Finset.mem_filter.mp hu'
          exact h_root_coset u huU hi₂u a₁ ha₁u
  ext ⟨i₁, i₂⟩
  have hcoeff := congrArg (fun f : F[X] ↦ f.coeff i₁.val) (hp_zero (r₂ - i₂.val) i₂ rfl)
  rwa [coeff_zmodWordToPoly_val, coeff_zero] at hcoeff

end AbelianCheckPositions

end Papers.arxiv_2401_16911
