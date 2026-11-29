import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R1

/-!
# Many pair gaps at one midpoint

Partition the ordered pairs by their sum. In a fixed fiber the unsigned
gap and a bit specifying the order recover both endpoints. Counting that
fiber therefore loses at most a factor of two.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R1.H1 := by
  classical
  intro N A hN sub
  let centers := Icc 1 (2*N)
  let total := fun p : ℕ × ℕ => p.1 + p.2
  let fiber := fun s => (A ×ˢ A).filter (fun p => total p = s)
  have lands : ((A ×ˢ A : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).MapsTo total centers := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hx1,hxN⟩ := mem_Icc.mp (sub hx)
    obtain ⟨hy1,hyN⟩ := mem_Icc.mp (sub hy)
    exact mem_Icc.mpr (show 1 ≤ p.1+p.2 ∧ p.1+p.2 ≤ 2*N by omega)
  obtain ⟨s,_,peak⟩ := exists_max_image centers (fun t => (fiber t).card)
    (show centers.Nonempty from ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩)
  have mass : A.card^2 ≤ 2*N*(fiber s).card := calc
    A.card^2 = (A ×ˢ A).card := by simp [sq]
    _ = ∑ t ∈ centers, (fiber t).card := card_eq_sum_card_fiberwise lands
    _ ≤ ∑ _t ∈ centers, (fiber s).card := sum_le_sum peak
    _ = 2*N*(fiber s).card := by simp [centers]
  let gap := fun p : ℕ × ℕ => max p.1 p.2 - min p.1 p.2
  let D := (fiber s).image gap
  let tag := fun p : ℕ × ℕ => (decide (p.2 ≤ p.1), gap p)
  have count : (fiber s).card ≤ 2*D.card := by
    have maps : ((fiber s : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).MapsTo tag
        ((univ ×ˢ D : Finset (Bool × ℕ)) : Set (Bool × ℕ)) :=
      fun p hp => mem_product.mpr ⟨mem_univ _,mem_image_of_mem gap hp⟩
    have inj : ((fiber s : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).InjOn tag := by
      rintro ⟨x,y⟩ hp ⟨u,v⟩ hq he
      have sp : x+y=s := (mem_filter.mp hp).2
      have sq' : u+v=s := (mem_filter.mp hq).2
      have order := congrArg Prod.fst he
      have eqgap := congrArg Prod.snd he
      change decide (y ≤ x) = decide (v ≤ u) at order
      change max x y - min x y = max u v - min u v at eqgap
      by_cases left : y ≤ x
      · have right : v ≤ u := by simpa [left] using order.symm
        rw [max_eq_left left,min_eq_right left,max_eq_left right,min_eq_right right] at eqgap
        exact Prod.ext (by omega) (by omega)
      · have right : ¬ v ≤ u := by simpa [left] using order.symm
        have xy := Nat.le_of_lt (Nat.lt_of_not_ge left)
        have uv := Nat.le_of_lt (Nat.lt_of_not_ge right)
        rw [max_eq_right xy,min_eq_left xy,max_eq_right uv,min_eq_left uv] at eqgap
        exact Prod.ext (by omega) (by omega)
    simpa using card_le_card_of_injOn tag maps inj
  refine ⟨s,D,?_,?_⟩
  · calc
      A.card^2 ≤ 2*N*(fiber s).card := mass
      _ ≤ 2*N*(2*D.card) := Nat.mul_le_mul_left _ count
      _ = 4*N*D.card := by ring
  · intro d hd
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hd
    obtain ⟨hpair,hs⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hpair
    change x+y=s at hs
    by_cases h : y ≤ x
    · exact ⟨x,hx,y,hy,hs,by simp [gap,max_eq_left h,min_eq_right h,Nat.add_sub_of_le h]⟩
    · have h' := Nat.le_of_lt (Nat.lt_of_not_ge h)
      exact ⟨y,hy,x,hx,by omega,by simp [gap,max_eq_right h',min_eq_left h',Nat.add_sub_of_le h']⟩
