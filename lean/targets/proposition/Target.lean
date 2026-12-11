import Mathlib

/-- Setting of note.tex §1: `X` is closed under conjugation by `H = ⟨X⟩`. -/
def wpConjClosed {G : Type} [Group G] (X : Set G) : Prop :=
  ∀ h ∈ Subgroup.closure X, ∀ x ∈ X, h * x * h⁻¹ ∈ X

/-- `Z = Z(H)`, the center of `H = ⟨X⟩`, as a subset of `G`. -/
def wpZ {G : Type} [Group G] (X : Set G) : Set G :=
  {z | z ∈ Subgroup.closure X ∧ ∀ h ∈ Subgroup.closure X, z * h = h * z}

/-- `x` and `y` lie in the same `H`-conjugation orbit. -/
def wpConjRel {G : Type} [Group G] (X : Set G) (x y : X) : Prop :=
  ∃ h ∈ Subgroup.closure X, (y : G) = h * (x : G) * h⁻¹

/-- `k = |Ω| = |X/H|`, the number of `H`-conjugation orbits in `X`. -/
noncomputable def wpOrbitCount {G : Type} [Group G] (X : Set G) : ℕ :=
  Nat.card (Quot (wpConjRel X))

/-- Good involution (note.tex eq:good): `ρ² = id`, `ρ s_x = s_x ρ`,
`s_{ρ(x)} = s_x⁻¹`, with `s_x(y) = x y x⁻¹`. -/
def wpIsGood {G : Type} [Group G] (X : Set G) (ρ : X → X) : Prop :=
  (∀ x, ρ (ρ x) = x) ∧
  (∀ x y w : X, (w : G) = (x : G) * y * (x : G)⁻¹ →
      ((ρ w : X) : G) = (x : G) * (ρ y : G) * (x : G)⁻¹) ∧
  (∀ x y : X, (ρ x : G) * (y : G) * (ρ x : G)⁻¹ = (x : G)⁻¹ * (y : G) * (x : G))

/-- `|Good(Conj X)|`. -/
noncomputable def wpGoodCount {G : Type} [Group G] (X : Set G) : ℕ :=
  Nat.card {ρ : X → X // wpIsGood X ρ}

/-- Quandle automorphism (note.tex §1): bijection `f : X → X` with
`f(s_x(y)) = s_{f(x)}(f(y))`. -/
def wpIsQAut {G : Type} [Group G] (X : Set G) (f : X ≃ X) : Prop :=
  ∀ x y w : X, (w : G) = (x : G) * y * (x : G)⁻¹ →
    ((f w : X) : G) = (f x : G) * (f y : G) * (f x : G)⁻¹

/-- `|Aut(Conj X)|`. -/
noncomputable def wpAutCount {G : Type} [Group G] (X : Set G) : ℕ :=
  Nat.card {f : X ≃ X // wpIsQAut X f}

/-- The witness `X = {i, -i, j, -j}` in Mathlib's `QuaternionGroup 2 = Q₈`:
`i = a 1`, `-i = a 3`, `j = xa 0`, `-j = xa 2` (and `-1 = a 2`). -/
def wpQ8X : Set (QuaternionGroup 2) :=
  {QuaternionGroup.a 1, QuaternionGroup.a 3, QuaternionGroup.xa 0, QuaternionGroup.xa 2}

/-- Proposition 1 (note.tex `prop:q8`) and the resulting negative answer to
Ta's Problem 11.7. -/
def wishpool_target_prop : Prop :=
  (wpConjClosed wpQ8X ∧ Subgroup.closure wpQ8X = ⊤ ∧ Nat.card (wpZ wpQ8X) = 2 ∧
    wpOrbitCount wpQ8X = 2 ∧ wpGoodCount wpQ8X = 4 ∧
    4 = min 8 (2 ^ 2) ∧ wpAutCount wpQ8X = 8) ∧
  ¬ (∀ (G : Type) [Group G] [Finite G] (X : Set G),
      X.Nonempty → wpConjClosed X → 2 ≤ Nat.card (wpZ X) → 2 ≤ wpOrbitCount X →
        wpGoodCount X < min (wpAutCount X) (Nat.card (wpZ X) ^ wpOrbitCount X))
