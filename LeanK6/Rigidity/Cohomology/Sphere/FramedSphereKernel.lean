/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.Rigidity.Cohomology.Sphere.PoleCarry

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Geo.Latitude

variable {n : ℕ}

/-- A based null-homotopy on the spherical chart deforms the original
affine loop into a loop entirely within the gauge fibre. -/
theorem homotopy_into_fibre {x : Ordered (n+3)} (b : Path x x)
    (H : (b.map (normalize n).continuous).Homotopy (Path.refl (normalize n x))) :
    ∃ c : Path x x, b.Homotopic c ∧ ∀ t, normalize n (c t) = normalize n x := by
  let G := affineHomeo n
  let P (u : unitInterval) := G.symm (b u)
  have pc : Continuous P := G.symm.continuous.comp b.continuous
  have flat (u : unitInterval) : (P u).1.val.1 = normalize n (b u) := by
    rw [← G.apply_symm_apply (b u)]
    exact (norm_affine (P u)).symm
  let a (w : unitInterval × unitInterval) (i : Fin (n+2)) := (H w).1.val i
  have ac : Continuous a := continuous_pi fun i => (finiteMark n i).continuous.comp H.continuous
  let p (u : unitInterval) := (P u).1.val.2
  have pcont : Continuous p :=
    continuous_snd.comp (continuous_subtypeVal.comp (continuous_fst.comp pc))
  have avoids (u : unitInterval) (i : Fin (n+2)) : p u ≠ a (0,u) i := by
    have v : H (0,u) = normalize n (b u) := H.toHomotopy.apply_zero u
    change p u ≠ (H (0,u)).1.val i
    rw [v]
    change p u ≠ (normalize n (b u)).1.val i
    rw [←flat]
    exact (P u).1.property i
  obtain ⟨q,hq,q0,qfix⟩ := PoleMotion.carry a p ac pcont (fun w => (H w).1.property.1) avoids
  let W (w : unitInterval × unitInterval) : Params n :=
    (⟨(H w,q w),hq w⟩,(P w.2).2)
  have wc : Continuous W :=
    ((H.continuous.prodMk q.continuous).subtype_mk _).prodMk
    (continuous_snd.comp (pc.comp continuous_snd))
  let B : C(unitInterval × unitInterval, Ordered (n+3)) :=
    ⟨fun w => G (W w),G.continuous.comp wc⟩
  have bproj (w : unitInterval × unitInterval) : normalize n (B w) = H w :=
    norm_affine (W w)
  have b0 (u : unitInterval) : B (0,u) = b u := by
    change G (W (0,u)) = _
    rw [← G.apply_symm_apply (b u)]
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · exact (H.toHomotopy.apply_zero u).trans (flat u).symm
      · exact q0 u
    · rfl
  have bfix (w : unitInterval × unitInterval) (hw : w.2 ∈ ({0,1} : Set unitInterval)) :
      B w = b w.2 := by
    have hh (t : unitInterval) : H (t,w.2) = normalize n (b w.2) :=
      H.eq_fst t hw
    change G (W w) = _
    rw [← G.apply_symm_apply (b w.2)]
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · exact (hh w.1).trans (flat w.2).symm
      · apply qfix
        intro t
        exact congrArg (fun v : F n => v.1.val) ((hh t).trans (hh 0).symm)
    · rfl
  let c : Path x x :=
    ⟨⟨fun t => B (1,t),B.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      (bfix (1,0) (Or.inl rfl)).trans b.source,(bfix (1,1) (Or.inr rfl)).trans b.target⟩
  refine ⟨c,?_,?_⟩
  · exact ⟨{
      toFun := B
      continuous_toFun := B.continuous
      map_zero_left := b0
      map_one_left := fun _ => rfl
      prop' := fun t u e => bfix (t,u) e }⟩
  · intro t
    exact (bproj (1,t)).trans (H.toHomotopy.apply_one t)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart



noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Special
open Endpoint Atlas.PathClasses
attribute [local instance] Path.Homotopic.setoid
open scoped Classical

section
variable {J : Type} [Fintype J] [DecidableEq J] (P : Subgroup (Equiv.Perm J))
  {X Z F : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Z]
  [TopologicalSpace F] [T2Space F] {q : X → Z}
  (D : Deck q P) (A : Action P F) (f : C(X,F))
  (e : ∀g x, f (D.move g x) = A.move g (f x)) (x : X) (y : SL J)

theorem pushDeck_kernel (g : FundamentalGroup Z (q x)) :
    pushDeck P D A f e x y g = 1 ↔
      ∃ b : Path x x, loop (b.map D.cont) = g ∧
        (b.map f.continuous).Homotopic (Path.refl (f x)) := by
  let E := endpoint P A (f x) y
  let C := closeEquiv D x
  let a₀ : Path x (D.move 1 x) := (Path.refl x).cast rfl (D.one x)
  have eq (a : Path x x) :
      close D x ⟨1,Quotient.mk _ (a.cast rfl (D.one x))⟩ = loop (a.map D.cont) := by
    rw [close_mk]
    apply congrArg loop
    exact Path.ext (funext fun _ => rfl)
  have start : close D x ⟨1,Quotient.mk _ a₀⟩ = 1 := eq (Path.refl x)
  have routeOne : pushRoute (ofDeck D) A f e x ⟨1,Quotient.mk _ a₀⟩ = E 1 := by
    calc
      _ = E (pushDeck P D A f e x y (close D x ⟨1,Quotient.mk _ a₀⟩)) :=
        (pushDeck_on_close P D A f e x y ⟨1,Quotient.mk _ a₀⟩).symm
      _ = E 1 := congrArg E ((congrArg (pushDeck P D A f e x y) start).trans (map_one _))
  have mapped (a : Path x x) :
      pushRoute (ofDeck D) A f e x ⟨1,Quotient.mk _ (a.cast rfl (D.one x))⟩ =
        ⟨1,castTo (A.one (f x)) (Quotient.mk _ (a.map f.continuous))⟩ := by
    rw [pushRoute_mk,castTo_mk]
    exact congrArg (fun h => (⟨(1:P), Quotient.mk _ h⟩ : A.Routes (f x))) (Path.ext (funext fun _ => rfl))
  constructor
  · intro hg
    obtain ⟨⟨l,v⟩,rfl⟩ := (close_bijective D x).surjective g
    induction v using Quotient.inductionOn with
    | _ a =>
      have rt : pushRoute (ofDeck D) A f e x ⟨l,Quotient.mk _ a⟩ = E 1 := by
        exact (pushDeck_on_close P D A f e x y ⟨l,Quotient.mk _ a⟩).symm.trans (congrArg E hg)
      have hlabel : l=1 := by
        have rd := congrArg Sigma.fst (rt.trans routeOne.symm)
        exact rd
      subst l
      let b : Path x x := a.cast rfl (D.one x).symm
      have ab : b.cast rfl (D.one x) = a := Path.ext (funext fun _ => rfl)
      rw [←ab,mapped] at rt
      rw [←routeOne,mapped] at rt
      refine ⟨b,?_,?_⟩
      · rw [←ab,eq]
      · have re : (Path.refl x).map f.continuous = Path.refl (f x) := Path.ext (funext fun _ => rfl)
        rw [←re]
        exact Quotient.exact ((castTo (A.one (f x))).injective (eq_of_heq (Sigma.mk.inj rt).2))
  · rintro ⟨b,rfl,h⟩
    apply E.injective
    have re : (Path.refl x).map f.continuous = Path.refl (f x) := Path.ext (funext fun _ => rfl)
    calc
      _ = pushRoute (ofDeck D) A f e x ⟨1,Quotient.mk _ (b.cast rfl (D.one x))⟩ :=
        (congrArg E (congrArg (pushDeck P D A f e x y) (eq b).symm)).trans
          (pushDeck_on_close P D A f e x y _)
      _ = pushRoute (ofDeck D) A f e x ⟨1,Quotient.mk _ a₀⟩ := by
        rw [mapped b, mapped (Path.refl x),re]
        exact congrArg (fun v => (⟨(1:P),castTo (A.one (f x)) v⟩ : A.Routes (f x)))
          (Quotient.sound h)
      _ = E 1 := routeOne

end
end LeanK6.PeriodMaps.Sphere.Geo.Special

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Atlas.PathClasses
attribute [local instance] Path.Homotopic.setoid

def FibreExact {m : ℕ} (C : ByLength m) : Prop :=
  ∀ {x : Ordered m} (b : Path x x),
    (b.map C.normalize.continuous).Homotopic (Path.refl (C.normalize x)) →
    ∃ c : Path x x, b.Homotopic c ∧ ∀ t, C.normalize (c t) = C.normalize x

private theorem fibreExact_transport {m n : ℕ} (e : m=n) (C : ByLength n)
    (h : FibreExact C) : FibreExact ((congrArg ByLength e).mpr C) := by
  subst m
  exact h

theorem byLength_fibreExact (m : ℕ) (h : 3≤m) : FibreExact (byLength m h) := by
  have he : m = (m-3)+3 := by omega
  unfold byLength
  apply fibreExact_transport he
  intro x b hb
  obtain ⟨H⟩ := hb
  exact homotopy_into_fibre b H

variable {α : Type*} (p : List α) (h : 3 ≤ p.length)
  (y : Special.SL (Fin p.length))

theorem framedSpherePush_kernel (g : FramedLifts.Γ p) :
    framedSpherePush p h y g = 1 ↔
      ∃ b : Path (Special.affineSource p) (Special.affineSource p),
        loop (b.map (FramedLifts.deck p).cont) = g ∧
        ∀ t, (byLength p.length h).normalize (b t) =
          (byLength p.length h).normalize (Special.affineSource p) := by
  let U := byLength p.length h
  apply (Special.pushDeck_kernel (young p.get) (FramedLifts.deck p) (lengthAction p h)
    U.normalize (fun g x => U.equivariant g.val x) (Special.affineSource p) y g).trans
  constructor
  · rintro ⟨b,rfl,hb⟩
    obtain ⟨c,q,hc⟩ := byLength_fibreExact p.length h b hb
    exact ⟨c,congrArg pack (Quotient.sound (q.map ⟨FramedLifts.projectFramed p,(FramedLifts.deck p).cont⟩)).symm,hc⟩
  · rintro ⟨b,rfl,hb⟩
    refine ⟨b,rfl,?_⟩
    have eq : b.map U.normalize.continuous = Path.refl (U.normalize (Special.affineSource p)) :=
      Path.ext (funext hb)
    rw [eq]

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
