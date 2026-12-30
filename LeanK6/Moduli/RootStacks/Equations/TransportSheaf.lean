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

public import LeanK6.Moduli.RootStacks.Equations.Transport
public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleSheaf

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
open CategoryTheory Algebraic.Fibered RootComparison.Etale
variable {S U V : Site} {P : Sieve S} (h : P ∈ etaleTopology S)
include h
namespace Frame.Transport


theorem unique_scalar (a b : S.unop)
    (e : ∀ {U : Site} (f : U ⟶ S), P f → f.unop.hom a = f.unop.hom b) :
    a = b := by
  have t : aeval (R:=ℂ) (fun _ : Unit => a) = aeval (fun _ : Unit => b) := by
    apply unique_algebra h
    intro U f hf
    ext
    rw [AlgHom.comp_apply,AlgHom.comp_apply,aeval_X,aeval_X,e f hf]
  simpa only [aeval_X] using DFunLike.congr_fun t (X ())

theorem glue_scalar (p : ∀ {U : Site} (f : U ⟶ S), P f → U.unop)
    (e : ∀ {U V : Site} (f : U ⟶ S) (hf : P f) (g : V ⟶ U),
      g.unop.hom (p f hf) = p (g ≫ f) (P.downward_closed hf g)) :
    ∃ a : S.unop, ∀ {U : Site} (f : U ⟶ S) (hf : P f), f.unop.hom a = p f hf := by
  obtain ⟨a,ha⟩ := glue_algebra h (fun f hf => aeval (R:=ℂ) (fun _ : Unit => p f hf))
    (by intro U V f hf g; ext; rw [AlgHom.comp_apply,aeval_X,aeval_X,e f hf g])
  exact ⟨a (X ()),fun f hf => by rw [← AlgHom.comp_apply,ha f hf,aeval_X]⟩

theorem glue_unit (p : ∀ {U : Site} (f : U ⟶ S), P f → U.unopˣ)
    (e : ∀ {U V : Site} (f : U ⟶ S) (hf : P f) (g : V ⟶ U),
      Units.map g.unop.hom.toMonoidHom (p f hf) = p (g ≫ f) (P.downward_closed hf g)) :
    ∃ a : S.unopˣ, ∀ {U : Site} (f : U ⟶ S) (hf : P f), Units.map f.unop.hom.toMonoidHom a = p f hf := by
  obtain ⟨a,ha⟩ := glue_scalar h (fun f hf => ↑(p f hf))
    (fun f hf g => congrArg Units.val (e f hf g))
  obtain ⟨b,hb⟩ := glue_scalar h (fun f hf => ↑(p f hf)⁻¹)
    (fun f hf g => congrArg Units.val ((map_inv _ _).trans (congrArg Inv.inv (e f hf g))))
  have t : a * b = 1 := unique_scalar h _ _ fun f hf => by
    rw [map_mul,ha f hf,hb f hf,Units.mul_inv,map_one]
  exact ⟨⟨a,b,t,(mul_comm _ _).trans t⟩,fun f hf => Units.ext (ha f hf)⟩

theorem unit_of_local {a : S.unop} (t : ∀ {U : Site} (f : U ⟶ S), P f → IsUnit (f.unop.hom a)) :
    IsUnit a := by
  obtain ⟨u,hu⟩ := glue_unit h (fun f hf => (t f hf).unit) (fun _ _ _ => Units.ext rfl)
  exact ⟨u,unique_scalar h _ _ (fun f hf => congrArg Units.val (hu f hf))⟩


variable {D : Tree m}

theorem common {x : Coarse T S.unop} {y : Coarse D S.unop}
    (e : ∀ {U : Site} (f : U ⟶ S), P f →
      (x.push f.unop.hom.toRingHom).Common (y.push f.unop.hom.toRingHom)) :
    x.Common y := by
  have m : x.Meets D := by
    apply unit_of_local h
    intro U f hf
    change IsUnit (f.unop.hom.toRingHom ((overlap T D).val x))
    rw [Test.map]
    exact (e f hf).meets
  have u {U : Site} (f : U ⟶ S) (hf : P f) :
      y.push f.unop.hom.toRingHom = (x.move D m).push f.unop.hom.toRingHom :=
    (e f hf).eq.trans (x.move_map _ m).symm
  exact ⟨m,Coarse.ext (funext fun k => unique_scalar h _ _
    fun f hf => congrFun (congrArg Coarse.shape (u f hf)) k)
    (funext fun k => unique_scalar h _ _
    fun f hf => congrFun (congrArg Coarse.normal (u f hf)) k)⟩

variable [Fact (2 ≤ m)] {x : Frame T r S.unop} {y : Frame D r S.unop}

theorem unique (a b : Transport x y)
    (e : ∀ {U : Site} (f : U ⟶ S), P f → push f.unop.hom a = push f.unop.hom b) :
    a = b := by
  exact ext fun k => Units.ext (unique_scalar h _ _ fun f hf =>
    congrArg (fun t => (t.scale k).val) (e f hf))

theorem glue
    (p : ∀ {U : Site} (f : U ⟶ S), P f →
      Transport (x.push f.unop.hom.toRingHom) (y.push f.unop.hom.toRingHom))
    (e : ∀ {U V : Site} (f : U ⟶ S) (hf : P f) (g : V ⟶ U),
      push g.unop.hom (p f hf) = p (g ≫ f) (P.downward_closed hf g)) :
    ∃ a : Transport x y, ∀ {U : Site} (f : U ⟶ S) (hf : P f), push f.unop.hom a = p f hf := by
  have b : x.base.Common y.base := common h fun f hf => (p f hf).base
  choose z hz using fun k => glue_unit h (fun f hf => (p f hf).scale k)
    (fun f hf g => congrArg (fun a => a.scale k) (e f hf g))
  have lin (k : Index m) : x.coeff k * z k ^ r = b.weight Fact.out k * y.coeff k := by
    apply Units.ext
    apply unique_scalar h
    intro U f hf
    have t : Units.map f.unop.hom.toRingHom.toMonoidHom (x.coeff k * z k ^ r) =
        Units.map f.unop.hom.toRingHom.toMonoidHom (b.weight Fact.out k * y.coeff k) := by
      rw [map_mul,map_pow,map_mul,hz k f hf,b.weight_push]
      exact (p f hf).linear k
    exact congrArg Units.val t
  have sec (k : Index m) : (z k : S.unop) * y.sectionVal k = x.sectionVal k := by
    apply unique_scalar h
    intro U f hf
    rw [map_mul,show f.unop.hom (z k) = _ from congrArg Units.val (hz k f hf)]
    exact (p f hf).sections k
  exact ⟨⟨b,z,lin,sec⟩,fun f hf => ext fun k => hz k f hf⟩

end Frame.Transport

end LeanK6.Divisibility.RootAlgebra
end
