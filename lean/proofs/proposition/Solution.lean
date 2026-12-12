-- Trureturing revision 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target

-- Replay the finite certificate from TaGoodInvolutionBoundRefutation.result
-- at Trureturing commit 5f1bb01d92f79c036c93b564d2a7931573620ef4
-- using the frozen set, quotient and cardinality definitions.

private def q8Witness : Finset (QuaternionGroup 2) :=
  {QuaternionGroup.a 1, QuaternionGroup.a 3, QuaternionGroup.xa 0, QuaternionGroup.xa 2}

private theorem q8WitnessMem (g : QuaternionGroup 2) :
    g ∈ q8Witness ↔ g ∈ wpQ8X := by
  simp [q8Witness, wpQ8X]

private instance : Fintype ↥wpQ8X :=
  Fintype.ofFinset q8Witness q8WitnessMem

private theorem q8Closed : wpConjClosed wpQ8X := by
  have closed : ∀ (g : QuaternionGroup 2) (x : wpQ8X),
      g * x.val * g⁻¹ ∈ q8Witness := by decide
  intro g _ x hx
  exact (q8WitnessMem _).mp (closed g ⟨x, hx⟩)

private theorem q8Closure : Subgroup.closure wpQ8X = ⊤ := by
  apply (Subgroup.eq_top_iff' _).mpr
  intro g
  have hi : QuaternionGroup.a 1 ∈ Subgroup.closure wpQ8X :=
    Subgroup.subset_closure ((q8WitnessMem _).mp (by decide))
  have hj : QuaternionGroup.xa 0 ∈ Subgroup.closure wpQ8X :=
    Subgroup.subset_closure ((q8WitnessMem _).mp (by decide))
  have normalForm : ∀ g : QuaternionGroup 2, ∃ n : Fin 4, ∃ b : Bool,
      g = (if b then QuaternionGroup.xa 0 else 1) * QuaternionGroup.a 1 ^ n.val := by
    decide
  obtain ⟨n, b, rfl⟩ := normalForm g
  apply Subgroup.mul_mem
  · cases b
    · exact Subgroup.one_mem _
    · exact hj
  · exact Subgroup.pow_mem _ hi _

private def q8CenterElements : Finset (QuaternionGroup 2) :=
  Finset.univ.filter fun z => ∀ h : QuaternionGroup 2, z * h = h * z

private instance : Fintype ↥(wpZ wpQ8X) :=
  Fintype.ofFinset q8CenterElements (fun z => by simp [q8CenterElements, wpZ, q8Closure])

private theorem q8CenterCount : Nat.card (wpZ wpQ8X) = 2 := by
  rw [Nat.card_eq_fintype_card] <;> decide

private def q8OrbitLabel (x : wpQ8X) : Bool :=
  decide (x.val = QuaternionGroup.a 1 ∨ x.val = QuaternionGroup.a 3)

private theorem q8OrbitCount : wpOrbitCount wpQ8X = 2 := by
  have orbitTest : ∀ x y : wpQ8X,
      (∃ g : QuaternionGroup 2, y.val = g * x.val * g⁻¹) ↔
        q8OrbitLabel x = q8OrbitLabel y := by decide
  have sameOrbit (x y : wpQ8X) :
      wpConjRel wpQ8X x y ↔ q8OrbitLabel x = q8OrbitLabel y := by
    simpa only [wpConjRel, q8Closure, Subgroup.mem_top, true_and] using orbitTest x y
  let toLabel : Quot (wpConjRel wpQ8X) → Bool :=
    Quot.lift q8OrbitLabel (fun x y h => (sameOrbit x y).mp h)
  have injective : Function.Injective toLabel := by
    intro a b
    revert b
    refine Quot.inductionOn a ?_
    intro x b
    refine Quot.inductionOn b ?_
    intro y equalLabels
    exact Quot.sound ((sameOrbit x y).mpr equalLabels)
  have surjective : Function.Surjective toLabel := by
    let i : wpQ8X := ⟨QuaternionGroup.a 1, (q8WitnessMem _).mp (by decide)⟩
    let j : wpQ8X := ⟨QuaternionGroup.xa 0, (q8WitnessMem _).mp (by decide)⟩
    intro b
    cases b
    · exact ⟨Quot.mk _ j, rfl⟩
    · exact ⟨Quot.mk _ i, rfl⟩
  change Nat.card (Quot (wpConjRel wpQ8X)) = 2
  calc
    _ = Nat.card Bool := Nat.card_congr (Equiv.ofBijective toLabel ⟨injective, surjective⟩)
    _ = 2 := by
      rw [Nat.card_eq_fintype_card] <;> decide

private instance (ρ : wpQ8X → wpQ8X) : Decidable (wpIsGood wpQ8X ρ) := by
  unfold wpIsGood
  infer_instance

private theorem q8GoodCount : wpGoodCount wpQ8X = 4 := by
  unfold wpGoodCount
  rw [Nat.card_eq_fintype_card] <;> decide

private def q8IsAutMap (f : wpQ8X → wpQ8X) : Prop :=
  Function.Bijective f ∧
    ∀ x y w : wpQ8X, w.val = x.val * y.val * x.val⁻¹ →
      (f w).val = (f x).val * (f y).val * (f x).val⁻¹

private instance (f : wpQ8X → wpQ8X) : Decidable (q8IsAutMap f) := by
  unfold q8IsAutMap Function.Bijective Function.Injective Function.Surjective
  infer_instance

private theorem q8AutCount : wpAutCount wpQ8X = 8 := by
  let toMap : {f : wpQ8X ≃ wpQ8X // wpIsQAut wpQ8X f} ≃
      {f : wpQ8X → wpQ8X // q8IsAutMap f} :=
    { toFun := fun f => ⟨f.val, ⟨f.val.bijective, f.property⟩⟩
      invFun := fun f => ⟨Equiv.ofBijective f.val f.property.1, f.property.2⟩
      left_inv := fun f => Subtype.ext (Equiv.ext (fun _ => rfl))
      right_inv := fun _ => rfl }
  unfold wpAutCount
  rw [Nat.card_congr toMap, Nat.card_eq_fintype_card] <;> decide

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨⟨q8Closed, q8Closure, q8CenterCount, q8OrbitCount, q8GoodCount, by decide,
    q8AutCount⟩, ?_⟩
  intro alwaysStrict
  have nonempty : wpQ8X.Nonempty :=
    ⟨QuaternionGroup.a 1, (q8WitnessMem _).mp (by decide)⟩
  have strict := alwaysStrict (QuaternionGroup 2) wpQ8X nonempty q8Closed
    (by simpa only [q8CenterCount] using le_refl (2 : ℕ))
    (by simpa only [q8OrbitCount] using le_refl (2 : ℕ))
  rw [q8GoodCount, q8AutCount, q8CenterCount, q8OrbitCount] at strict
  norm_num at strict
