import Target
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

private def t2Act (_ a' : Fin 2) : Fin 2 := a'

@[instance_reducible]
private def t2Rack : Rack (Fin 2) where
  act := t2Act
  self_distrib := rfl
  invAct := t2Act
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl

private def objT2 : TaObject false where
  carrier := Fin 2
  rack := t2Rack
  unary := Equiv.refl _
  map_unary := fun _ _ => rfl
  commute_unary := fun _ _ => rfl
  unary_eq_id := fun _ _ => rfl

private def r3Act (a b : Fin 3) : Fin 3 := 2 * a + 2 * b

@[instance_reducible]
private def r3Rack : Rack (Fin 3) where
  act := r3Act
  self_distrib := fun {x y z} => by revert x y z; decide
  invAct := r3Act
  left_inv := fun x y => by revert x y; decide
  right_inv := fun x y => by revert x y; decide

private def objR3 : TaObject false where
  carrier := Fin 3
  rack := r3Rack
  unary := Equiv.refl _
  map_unary := fun _ _ => rfl
  commute_unary := fun _ _ => rfl
  unary_eq_id := fun _ _ => rfl

private def x4Act : Option (Fin 3) → Option (Fin 3) → Option (Fin 3)
  | none, y => y
  | some _, none => none
  | some i, some j => some (2 * i + 2 * j)

@[instance_reducible]
private def x4Rack : Rack (Option (Fin 3)) where
  act := x4Act
  self_distrib := fun {x y z} => by revert x y z; decide
  invAct := x4Act
  left_inv := fun x y => by revert x y; decide
  right_inv := fun x y => by revert x y; decide

private def objX4 : TaObject false where
  carrier := Option (Fin 3)
  rack := x4Rack
  unary := Equiv.refl _
  map_unary := fun _ _ => rfl
  commute_unary := fun _ _ => rfl
  unary_eq_id := fun _ _ => rfl

private structure R3X4Hom where
  toFun : Fin 3 → Option (Fin 3)
  map_act : ∀ c1 c2 : Fin 3, toFun (r3Act c1 c2) = x4Act (toFun c1) (toFun c2)

private lemma r3x4Hom_ext {f g : R3X4Hom} (h : ∀ c, f.toFun c = g.toFun c) : f = g := by
  cases f; cases g; congr 1; funext c; exact h c

private lemma x4_medial_some (a b c d : Fin 3) :
    x4Act (x4Act (some a) (some b)) (x4Act (some c) (some d)) =
    x4Act (x4Act (some a) (some c)) (x4Act (some b) (some d)) := by
  revert a b c d; decide

private lemma homR3X4_none_or_some (f : R3X4Hom) :
    (∀ c : Fin 3, f.toFun c = none) ∨ (∀ c : Fin 3, ∃ i, f.toFun c = some i) := by
  have h01 : f.toFun 2 = x4Act (f.toFun 0) (f.toFun 1) := f.map_act 0 1
  have h10 : f.toFun 2 = x4Act (f.toFun 1) (f.toFun 0) := f.map_act 1 0
  have h02 : f.toFun 1 = x4Act (f.toFun 0) (f.toFun 2) := f.map_act 0 2
  have h20 : f.toFun 1 = x4Act (f.toFun 2) (f.toFun 0) := f.map_act 2 0
  cases hf0 : f.toFun 0 with
  | none =>
    left
    intro c
    rw [hf0] at h01 h10 h02 h20
    cases hf1 : f.toFun 1 with
    | none =>
      rw [hf1] at h01
      fin_cases c <;> simp [hf0, hf1, h01, x4Act]
    | some i =>
      rw [hf1] at h01 h10
      simp [x4Act] at h01 h10
      rw [h01] at h10
      cases h10
  | some i0 =>
    right
    cases hf1 : f.toFun 1 with
    | none =>
      rw [hf0, hf1] at h01 h10
      simp [x4Act] at h01 h10
      rw [h01] at h10
      cases h10
    | some i1 =>
      cases hf2 : f.toFun 2 with
      | none =>
        rw [hf0, hf2] at h02 h20
        simp [x4Act] at h02 h20
        rw [h02] at h20
        cases h20
      | some i2 =>
        intro c
        fin_cases c
        · exact ⟨i0, hf0⟩
        · exact ⟨i1, hf1⟩
        · exact ⟨i2, hf2⟩

private def homR3X4Act (f g : R3X4Hom) : R3X4Hom where
  toFun c := x4Act (f.toFun c) (g.toFun c)
  map_act c1 c2 := by
    rw [f.map_act c1 c2, g.map_act c1 c2]
    rcases homR3X4_none_or_some f with hfN | hfS
    · simp [hfN c1, hfN c2, x4Act]
    · rcases homR3X4_none_or_some g with hgN | hgS
      · rcases hfS c1 with ⟨a, ha⟩
        rcases hfS c2 with ⟨b, hb⟩
        simp [ha, hb, hgN c1, hgN c2, x4Act]
      · rcases hfS c1 with ⟨a, ha⟩
        rcases hfS c2 with ⟨c, hc⟩
        rcases hgS c1 with ⟨b, hb⟩
        rcases hgS c2 with ⟨d, hd⟩
        rw [ha, hb, hc, hd]
        exact x4_medial_some a c b d

@[instance_reducible]
private def homR3X4Rack : Rack R3X4Hom where
  act := homR3X4Act
  self_distrib := fun {f g h} => r3x4Hom_ext fun c => @Shelf.self_distrib _ x4Rack.toShelf (f.toFun c) (g.toFun c) (h.toFun c)
  invAct := homR3X4Act
  left_inv := fun f g => r3x4Hom_ext fun c => @Rack.left_inv _ x4Rack (f.toFun c) (g.toFun c)
  right_inv := fun f g => r3x4Hom_ext fun c => @Rack.right_inv _ x4Rack (f.toFun c) (g.toFun c)

private def objHomR3X4 : TaObject false where
  carrier := R3X4Hom
  rack := homR3X4Rack
  unary := Equiv.refl _
  map_unary := fun _ _ => rfl
  commute_unary := fun _ _ => rfl
  unary_eq_id := fun _ _ => rfl

private lemma finite_taBihom_T2_T2_HomR3X4 : Finite (TaBihom objT2 objT2 objHomR3X4) := by
  refine Finite.of_injective
    (fun (h : TaBihom objT2 objT2 objHomR3X4) (a b : Fin 2) (c : Fin 3) => (h.toFun a b : R3X4Hom).toFun c) ?_
  intro h1 h2 heq
  cases h1; cases h2
  congr 1
  funext (a : Fin 2) (b : Fin 2)
  exact r3x4Hom_ext fun c => congrFun (congrFun (congrFun heq a) b) c

private def constNoneHom : R3X4Hom where
  toFun _ := none
  map_act _ _ := rfl

private def someHom : R3X4Hom where
  toFun c := some c
  map_act _ _ := rfl

private def witnessH0 : TaBihom objT2 objT2 objHomR3X4 where
  toFun := fun (a b : Fin 2) => if a = 0 ∧ b = 0 then constNoneHom else someHom
  map_left := fun (a a' b : Fin 2) => r3x4Hom_ext fun (c : Fin 3) => by
    fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases c <;> decide
  map_right := fun (a b b' : Fin 2) => r3x4Hom_ext fun (c : Fin 3) => by
    fin_cases a <;> fin_cases b <;> fin_cases b' <;> fin_cases c <;> decide
  unary_left := fun _ _ => rfl
  unary_right := fun _ _ => rfl

private def taHomComp {A B C : TaObject false} (g : TaHom B C) (f : TaHom A B) : TaHom A C :=
  ⟨⟨fun a => g.val (f.val a), fun {a1 a2} => by
    have hf : f.val (@Shelf.act A.carrier A.rack.toShelf a1 a2) =
      @Shelf.act B.carrier B.rack.toShelf (f.val a1) (f.val a2) := f.val.map_act'
    have hg : g.val (@Shelf.act B.carrier B.rack.toShelf (f.val a1) (f.val a2)) =
      @Shelf.act C.carrier C.rack.toShelf (g.val (f.val a1)) (g.val (f.val a2)) := g.val.map_act'
    exact (congrArg g.val hf).trans hg⟩,
   fun a => by rw [A.unary_eq_id rfl, C.unary_eq_id rfl]⟩

private noncomputable def forwardR_bh (T : TaTensorProduct false)
    (h : TaBihom objT2 objT2 objHomR3X4) :
    TaBihom (T.obj objT2 objT2) objR3 objX4 :=
  let g : TaHom (T.obj objT2 objT2) objHomR3X4 :=
    Classical.choose ((T.tensor objT2 objT2).universal objHomR3X4 h)
  { toFun := fun u (c : Fin 3) => (g.val u : R3X4Hom).toFun c
    map_left := fun u1 u2 (c : Fin 3) => by
      have hg : g.val (@Shelf.act _ (T.obj objT2 objT2).rack.toShelf u1 u2) =
        homR3X4Act (g.val u1) (g.val u2) := g.val.map_act'
      exact congrArg (fun (k : R3X4Hom) => k.toFun c) hg
    map_right := fun u (c1 c2 : Fin 3) => (g.val u : R3X4Hom).map_act c1 c2
    unary_left := fun u c => by
      rw [(T.obj objT2 objT2).unary_eq_id rfl]; rfl
    unary_right := fun _ _ => rfl }

private noncomputable def forwardR (T : TaTensorProduct false)
    (h : TaBihom objT2 objT2 objHomR3X4) :
    TaHom (T.obj (T.obj objT2 objT2) objR3) objX4 :=
  Classical.choose ((T.tensor (T.obj objT2 objT2) objR3).universal objX4 (forwardR_bh T h))

private lemma forwardR_pure (T : TaTensorProduct false)
    (h : TaBihom objT2 objT2 objHomR3X4) (a b : Fin 2) (c : Fin 3) :
    (forwardR T h).val ((T.tensor (T.obj objT2 objT2) objR3).pure.toFun
      ((T.tensor objT2 objT2).pure.toFun a b) c) = (h.toFun a b : R3X4Hom).toFun c := by
  have h1 := (Classical.choose_spec
    ((T.tensor (T.obj objT2 objT2) objR3).universal objX4 (forwardR_bh T h))).1
    ((T.tensor objT2 objT2).pure.toFun a b) c
  have h2 := (Classical.choose_spec ((T.tensor objT2 objT2).universal objHomR3X4 h)).1 a b
  exact h1.trans (congrArg (fun (k : R3X4Hom) => k.toFun c) h2)

private lemma forwardR_injective (T : TaTensorProduct false) :
    Function.Injective (forwardR T) := by
  intro h1 h2 heq
  have hfn : ∀ (a b : Fin 2) (c : Fin 3), (h1.toFun a b : R3X4Hom).toFun c = (h2.toFun a b : R3X4Hom).toFun c := by
    intro a b c
    rw [← forwardR_pure T h1 a b c, ← forwardR_pure T h2 a b c, heq]
  cases h1; cases h2
  congr 1
  funext (a : Fin 2) (b : Fin 2)
  exact r3x4Hom_ext (hfn a b)

private def evalL (T : TaTensorProduct false)
    (H : TaHom (T.obj objT2 (T.obj objT2 objR3)) objX4) :
    TaBihom objT2 objT2 objHomR3X4 where
  toFun := fun a b =>
    ({ toFun := fun (c : Fin 3) => H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun a
        ((T.tensor objT2 objR3).pure.toFun b c))
       map_act := fun c1 c2 =>
        (congrArg (fun x => H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun a x))
          ((T.tensor objT2 objR3).pure.map_right b c1 c2)).trans
        ((congrArg H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.map_right a _ _)).trans
          H.val.map_act') } : R3X4Hom)
  map_left := fun a1 a2 _ => r3x4Hom_ext fun _ =>
    (congrArg H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.map_left a1 a2 _)).trans
      H.val.map_act'
  map_right := fun a b1 b2 => r3x4Hom_ext fun (c : Fin 3) =>
    (congrArg (fun x => H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun a x))
      ((T.tensor objT2 objR3).pure.map_left b1 b2 c)).trans
    ((congrArg H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.map_right a _ _)).trans
      H.val.map_act')
  unary_left := fun _ _ => rfl
  unary_right := fun _ _ => rfl

private lemma evalL_injective (T : TaTensorProduct false) :
    Function.Injective (evalL T) := by
  intro H1 H2 heq
  have hslice : ∀ a : objT2.carrier, ∀ u : (T.obj objT2 objR3).carrier,
      H1.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun a u) =
      H2.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun a u) := by
    intro a
    let fB : TaBihom objT2 objR3 objX4 :=
      { toFun := fun b c => H1.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun a
          ((T.tensor objT2 objR3).pure.toFun b c))
        map_left := fun b1 b2 c =>
          (congrArg (fun x => H1.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun a x))
            ((T.tensor objT2 objR3).pure.map_left b1 b2 c)).trans
          ((congrArg H1.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.map_right a _ _)).trans
            H1.val.map_act')
        map_right := fun b c1 c2 =>
          (congrArg (fun x => H1.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun a x))
            ((T.tensor objT2 objR3).pure.map_right b c1 c2)).trans
          ((congrArg H1.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.map_right a _ _)).trans
            H1.val.map_act')
        unary_left := fun _ _ => rfl
        unary_right := fun _ _ => rfl }
    let g1 : TaHom (T.obj objT2 objR3) objX4 :=
      ⟨⟨fun u => H1.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun a u),
        fun {u1 u2} =>
          (congrArg H1.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.map_right a u1 u2)).trans
            H1.val.map_act'⟩,
       fun u => by rw [(T.obj objT2 objR3).unary_eq_id rfl, objX4.unary_eq_id rfl]⟩
    let g2 : TaHom (T.obj objT2 objR3) objX4 :=
      ⟨⟨fun u => H2.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun a u),
        fun {u1 u2} =>
          (congrArg H2.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.map_right a u1 u2)).trans
            H2.val.map_act'⟩,
       fun u => by rw [(T.obj objT2 objR3).unary_eq_id rfl, objX4.unary_eq_id rfl]⟩
    rcases (T.tensor objT2 objR3).universal objX4 fB with ⟨g, _, hg_uniq⟩
    have hg1 : g1 = g := hg_uniq g1 (fun _ _ => rfl)
    have hg2 : g2 = g := hg_uniq g2 (fun (b : Fin 2) (c : Fin 3) => by
      have := congrArg (fun (k : TaBihom objT2 objT2 objHomR3X4) => (k.toFun a b : R3X4Hom).toFun c) heq
      exact this.symm)
    intro u
    exact congrArg (fun (k : TaHom (T.obj objT2 objR3) objX4) => k.val u) (hg1.trans hg2.symm)
  let fA : TaBihom objT2 (T.obj objT2 objR3) objX4 :=
    { toFun := fun a u => H1.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun a u)
      map_left := fun a1 a2 u => by
        rw [(T.tensor objT2 (T.obj objT2 objR3)).pure.map_left]
        exact H1.val.map_act'
      map_right := fun a u1 u2 => by
        rw [(T.tensor objT2 (T.obj objT2 objR3)).pure.map_right]
        exact H1.val.map_act'
      unary_left := fun _ _ => rfl
      unary_right := fun a u => by
        rw [(T.obj objT2 objR3).unary_eq_id rfl, objX4.unary_eq_id rfl] }
  rcases (T.tensor objT2 (T.obj objT2 objR3)).universal objX4 fA with ⟨H, _, hH_uniq⟩
  exact (hH_uniq H1 (fun _ _ => rfl)).trans (hH_uniq H2 (fun a u => (hslice a u).symm)).symm

private lemma witnessH0_not_in_range (T : TaTensorProduct false) :
    ∀ H : TaHom (T.obj objT2 (T.obj objT2 objR3)) objX4, evalL T H ≠ witnessH0 := by
  intro H heq
  have hval : ∀ (a b : Fin 2) (c : Fin 3),
      H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun a
        ((T.tensor objT2 objR3).pure.toFun b c)) = (witnessH0.toFun a b : R3X4Hom).toFun c :=
    fun a b c => congrArg (fun (k : TaBihom objT2 objT2 objHomR3X4) => (k.toFun a b : R3X4Hom).toFun c) heq
  let u1 := (T.tensor objT2 objR3).pure.toFun (0 : Fin 2) (0 : Fin 3)
  let u2 := (T.tensor objT2 objR3).pure.toFun (1 : Fin 2) (1 : Fin 3)
  let u := @Shelf.act _ (T.obj objT2 objR3).rack.toShelf u1 u2
  have h0u : H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun (0 : Fin 2) u) = some (1 : Fin 3) := by
    have h1 : H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun (0 : Fin 2) u) =
        x4Act (H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun (0 : Fin 2) u1))
              (H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun (0 : Fin 2) u2)) :=
      (congrArg H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.map_right (0 : Fin 2) u1 u2)).trans
        H.val.map_act'
    rw [h1, hval 0 0 0, hval 0 1 1]
    rfl
  have h1u : H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun (1 : Fin 2) u) = some (2 : Fin 3) := by
    have h1 : H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun (1 : Fin 2) u) =
        x4Act (H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun (1 : Fin 2) u1))
              (H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun (1 : Fin 2) u2)) :=
      (congrArg H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.map_right (1 : Fin 2) u1 u2)).trans
        H.val.map_act'
    rw [h1, hval 1 0 0, hval 1 1 1]
    rfl
  have hact : H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun (1 : Fin 2) u) =
      x4Act (H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun (0 : Fin 2) u))
            (H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.toFun (1 : Fin 2) u)) :=
    (congrArg H.val ((T.tensor objT2 (T.obj objT2 objR3)).pure.map_left (0 : Fin 2) (1 : Fin 2) u)).trans
      H.val.map_act'
  rw [h0u, h1u] at hact
  change (some (2 : Fin 3)) = some (0 : Fin 3) at hact
  exact absurd (Option.some.inj hact) (by decide)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨T, α, hbij, _⟩
  have : Finite (TaBihom objT2 objT2 objHomR3X4) := finite_taBihom_T2_T2_HomR3X4
  let α0 := α objT2 objT2 objR3
  have hbij0 : Function.Bijective α0.val := hbij objT2 objT2 objR3
  let φ : TaBihom objT2 objT2 objHomR3X4 → TaBihom objT2 objT2 objHomR3X4 :=
    fun h => evalL T (taHomComp (forwardR T h) α0)
  have hφ_inj : Function.Injective φ := by
    intro h1 h2 heq
    have hcomp : taHomComp (forwardR T h1) α0 = taHomComp (forwardR T h2) α0 :=
      evalL_injective T heq
    have hf : forwardR T h1 = forwardR T h2 := by
      apply Subtype.ext
      apply ShelfHom.ext
      funext y
      rcases hbij0.2 y with ⟨x, rfl⟩
      exact congrArg (fun (k : TaHom _ _) => k.val x) hcomp
    exact forwardR_injective T hf
  have hφ_surj : Function.Surjective φ := Finite.surjective_of_injective hφ_inj
  rcases hφ_surj witnessH0 with ⟨h, hh⟩
  exact witnessH0_not_in_range T (taHomComp (forwardR T h) α0) hh

