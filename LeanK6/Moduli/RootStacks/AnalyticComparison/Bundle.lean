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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.Reindex

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootComparison
open CategoryTheory LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical

variable {A B : Orbifold.Atlas} {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W]

theorem local_lift {p : C(Z,Y)} (S : GroupoidEquivalence.Sections p) (g : C(W,Y)) (x : W) :
    ∃ u : Set W, x ∈ u ∧ IsOpen u ∧ ∃ h : C(u,Z), ∀ t, p (h t) = g t := by
  let u := g ⁻¹' S.U (g x)
  have h : ContinuousOn (fun t => S.s (g x) (g t)) u :=
    (S.cont (g x)).comp g.continuous.continuousOn (fun _ e => e)
  exact ⟨u,S.mem _,(S.op _).preimage g.continuous,
    ⟨_,continuousOn_iff_continuous_domRestrict.mp h⟩,fun y => S.proj _ _ y.property⟩

def composeSections {p : C(Z,Y)} {q : C(W,Z)} (S : GroupoidEquivalence.Sections p) (T : GroupoidEquivalence.Sections q) :
    GroupoidEquivalence.Sections (p.comp q) :=
  GroupoidEquivalence.Sections.make (fun y => by
    let s : C(S.U y,Z) := ⟨_,continuousOn_iff_continuous_domRestrict.mp (S.cont y)⟩
    obtain ⟨u,h,op,r,e⟩ := local_lift T s ⟨y,S.mem y⟩
    let v := Subtype.val '' u
    have hv : v ⊆ S.U y := by rintro _ ⟨z,_,rfl⟩; exact z.property
    have h' (z : v) : (⟨z,hv z.property⟩ : S.U y) ∈ u := by
      rcases z with ⟨_,t,ht,rfl⟩
      exact ht
    let i : C(v,u) := ⟨fun z => ⟨⟨z,hv z.property⟩,h' z⟩,
      (continuous_subtypeVal.subtype_mk (fun z : v => hv z.property)).subtype_mk h'⟩
    refine ⟨v,⟨_,h,rfl⟩,(S.op y).isOpenEmbedding_subtypeVal.isOpenMap _ op,r.comp i,fun z => ?_⟩
    change p (q (r (i z))) = _
    rw [e]
    exact S.proj y _ (hv z.property))

namespace Reindex
variable {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
    (A : Orbifold.Atlas) (f : C(N,A.Obj)) (g : C(X,A.Obj))

structure Bundle where
  chart : Point A f
  frame : X
  iso : f chart.val ⟶ g frame

namespace Bundle

def coords (x : Bundle A f g) : Point A f × X × Orbifold.Arrow A.Obj :=
  (x.chart,x.frame,pack x.iso)

instance top : TopologicalSpace (Bundle A f g) := TopologicalSpace.induced (coords A f g) inferInstance

def first : C(Bundle A f g,Point A f) := ⟨Bundle.chart,(continuous_induced_dom (f:=coords A f g)).fst⟩
def second : C(Bundle A f g,X) := ⟨Bundle.frame,(continuous_induced_dom (f:=coords A f g)).snd.fst⟩

variable {A f g}

theorem cont_iso (x : C(Y,Bundle A f g)) : Continuous (fun t => pack (x t).iso) :=
  (continuous_induced_dom (f:=coords A f g)).snd.snd.comp x.continuous

theorem pack_eqToHom {a b : A.Obj} (e : a = b) : pack (eqToHom e) = pack (𝟙 a) := by
  subst b
  rfl

def left (S : GroupoidEquivalence.Sections g) : GroupoidEquivalence.Sections (first A f g) :=
  GroupoidEquivalence.Sections.make (fun n => by
    obtain ⟨u,h,op,s,e⟩ := local_lift S (f.comp (homeo A f).toContinuousMap) n
    refine ⟨u,h,op,⟨fun z => ⟨z.val,s z,eqToHom (e z).symm⟩,?_⟩,fun _ => rfl⟩
    apply continuous_induced_rng.mpr
    exact continuous_subtypeVal.prodMk (s.continuous.prodMk
      ((A.unit.comp ((cont_forget A f).comp continuous_subtypeVal)).congr
        (fun t => (pack_eqToHom (e t).symm).symm))))

def right (h : Covers A f) : GroupoidEquivalence.Sections (second A f g) :=
  GroupoidEquivalence.Sections.make (fun x => by
    obtain ⟨u,op,mem,s,p,hp⟩ := h (g x)
    let v := g ⁻¹' u
    let i : C(v,u) := ⟨fun y => ⟨g y,y.property⟩,
      (g.continuous.comp continuous_subtypeVal).subtype_mk _⟩
    let c := (homeo A f).symm.toContinuousMap.comp (s.comp i)
    refine ⟨v,mem,op.preimage g.continuous,
      ⟨fun y => ⟨c y,y,p (i y)⟩,?_⟩,fun _ => rfl⟩
    exact continuous_induced_rng.mpr
      (c.continuous.prodMk (continuous_subtypeVal.prodMk (hp.comp i.continuous))))

variable (u v w : Bundle A f g)

def transport : (u.chart ⟶ v.chart) ≃ (g u.frame ⟶ g v.frame) where
  toFun p := inv u.iso ≫ (forget A f).map p ≫ v.iso
  invFun p := (show f u.chart.val ⟶ f v.chart.val from u.iso ≫ p ≫ inv v.iso)
  left_inv p := by
    change u.iso ≫ (inv u.iso ≫ (forget A f).map p ≫ v.iso) ≫ inv v.iso = (forget A f).map p
    simp
  right_inv p := by
    change inv u.iso ≫ (u.iso ≫ p ≫ inv v.iso) ≫ v.iso = p
    simp

@[simp] theorem transport_id : u.transport u (𝟙 _) = 𝟙 _ := by
  change inv u.iso ≫ 𝟙 _ ≫ u.iso = _
  simp

theorem transport_comp (p : u.chart ⟶ v.chart) (q : v.chart ⟶ w.chart) :
    u.transport w (p ≫ q) = u.transport v p ≫ v.transport w q := by
  simp [transport]

theorem continuous_transport [Regular A] (x y : C(Y,Bundle A f g))
    (a : ∀ t, (x t).chart ⟶ (y t).chart) :
    Continuous (fun t => pack (a t)) ↔
      Continuous (fun t => pack ((x t).transport (y t) (a t))) := by
  constructor
  · intro h
    have j := (cont_arrows A f a).mp h
    exact Regular.comp _ _ (Regular.inv _ (cont_iso x))
      (Regular.comp _ _ j.2.2 (cont_iso y))
  intro h
  refine (cont_arrows A f a).mpr ⟨((first A f g).comp x).continuous,
    ((first A f g).comp y).continuous,?_⟩
  have k := Regular.comp _ _ (cont_iso x) (Regular.comp _ _ h (Regular.inv _ (cont_iso y)))
  exact k.congr (fun t => congrArg (fun p => pack ((forget A f).map p))
      (((x t).transport (y t)).symm_apply_apply (a t)))

end Bundle

variable {A f g}

def comparison [Regular A] (h : Covers A f) : Span (atlas A f) A where
  X := Bundle A f (.id _)
  base := Bundle.first _ _ _
  over := Bundle.second _ _ _
  left := Bundle.left {
    U := fun _ => univ
    mem := fun _ => mem_univ _
    op := fun _ => isOpen_univ
    s := fun _ => id
    cont := fun _ => continuousOn_id
    proj := fun _ _ _ => rfl }
  right := Bundle.right h
  code := Bundle.transport
  code_id := Bundle.transport_id
  code_comp := Bundle.transport_comp
  continuous_iff := Bundle.continuous_transport

end Reindex

end LeanK6.Divisibility.RootComparison
end
