import CargarProdK
import DirectasK

/-! 保留起始时刻表的精确长度。已有验证处理三次投影和镜像，额外检查只读长度。 -/
namespace Audit592.Cost
open Particion592 Particion592.Nucleo Particion592.Reflejo Particion592.Verificador
variable {D : Nat} {A : Mundo} {R : Cabecera} {d : Menu} {o : Origenes}
  {E : Espejos} {t : Testigo} {l : List Nat} {s : Partes}

def ExD (D : Nat) (A : Mundo) (R : Cabecera) :=
  Marco A R (fun U => ¬Cubre D (concatenar R U))

def ResD (D : Nat) (A : Mundo) (R : Cabecera) :=
  ∀ U, Admite A R U → Cubre D (concatenar R U)

theorem startD {v : Inicio} {w : List Nat} (z : Muerto A) (g : d.bien A)
    (e : v.casa d) (len : v.horario.length ≤ D+2) (hw : ternaria w)
    (h1 : A.acepta (campo d.idiomas v.ab) w)
    (h2 : A.acepta (campo d.idiomas v.ac) w)
    (h3 : A.acepta (campo d.idiomas v.bc) w) : Cubre D w := by
  obtain ⟨T,h,q⟩ := g
  simp only [Inicio.casa,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨_,p⟩,a⟩,b⟩,c⟩ := e
  have u := encaja_bien q a
  have r := encaja_bien q b
  have j := encaja_bien q c
  rw [(q _ u.cota).2] at h1
  rw [(q _ r.cota).2] at h2
  rw [(q _ j.cota).2] at h3
  exact ⟨_,bien p 0 1 2,by rw [ordenes]; omega,.inl
    ⟨proyeccion z h p ⟨_,u,rfl⟩ (fun _ => rfl) hw h1,
     proyeccion z h p ⟨_,r,rfl⟩ (fun _ => rfl) hw h2,
     proyeccion z h p ⟨_,j,rfl⟩ (fun _ => rfl) hw h3⟩⟩

theorem solveD (z : Muerto A) (u : d.bien A) (v : Sirven A o)
    (len : t.arranque.horario.length ≤ D+2)
    (g : t.arranque.casa d) (b : t.chequear d o l) (e : Autorizadas A l s) :
    Cubre D (junta s) := by
  obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨a,f⟩ := Bool.and_eq_true_iff.mp a
  exact startD z u g len e.bien (consultar v a _ e) (consultar v f _ e) (consultar v c _ e)

theorem witnessD (z : Muerto A) (u : d.bien A) (v : Sirven A o) (f : E.fiel A)
    (e : Testigo.ver R d o E t) (len : t.arranque.horario.length ≤ D+2) :
    Deducible (ExD D A R) (mascara (declaraciones t.opt)) := by
  rintro _ ⟨U,a,contra,rfl⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨g,k⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨l,q⟩ := Bool.and_eq_true_iff.mp g
  obtain ⟨bound,p⟩ := Bool.and_eq_true_iff.mp l
  have n := eq_of_beq bound
  have b := elecciones a (by omega) (show propios R 0 t.opt from p) (fun i hi =>
    (Bool.not_eq_true _).mp (fun h => no ⟨i,en_mascara hi,h⟩))
  rw [n,← List.range_eq_range'] at b
  apply contra
  dsimp only at k
  split at k
  · exact solveD z u v len q k b
  obtain ⟨r,h⟩ := Bool.and_eq_true_iff.mp k
  have x := solveD z u v len q h (Autorizadas.giro f r b)
  rw [junta_gira] at x
  exact x.girar

theorem acceptD {bank : Coleccion Testigo}
    (z : Muerto A) (u : d.bien A) (v : Sirven A o) (f : E.fiel A)
    (e : bank.todas (Testigo.ver R d o E))
    (len : bank.todas (fun t => decide (t.arranque.horario.length ≤ D+2))) :
    Acredita (ExD D A R) (bancoP bank) := by
  intro i
  rw [bancoP,Coleccion.en_map]
  exact witnessD z u v f (Coleccion.de_todas e i) (of_decide_eq_true (Coleccion.de_todas len i))

theorem concludeD {r b : Banco} (e : Sigue (.rama r b) 0)
    (p : Acredita (ExD D A R) r) (u : Acredita (ExD D A R) b) :
    ResD D A R := by
  intro U h
  apply Classical.byContradiction
  intro no
  exact concluye e (acreditar p u) (valores A R U) ⟨U,h,no,rfl⟩

theorem profilesD {B : Banco} {T : Lote} {w : List Nat} {c : Nat}
    (z : Muerto A) (p : Acredita (ExD D A R) B)
    (e : comprobarUnas R B T c) (hw : ternaria w) (no : ¬Cubre D w) :
    ∀ i<T.k, A.acepta (campo T.p.b i) w=false := by
  obtain ⟨f,a⟩ := Bool.and_eq_true_iff.mp e
  simp only [Bool.and_eq_true,beq_iff_eq] at f
  let U : Textos := fun _ => w
  have g : Admite A R U := by
    intro j hj
    have eq : j=0 := by omega
    subst j
    refine ⟨hw,?_⟩
    rw [f.2]
    have e2 := complementario A 0 w
    rw [z w hw] at e2
    exact e2
  have h : ¬Cubre D (concatenar R U) := by
    unfold Nucleo.concatenar
    rw [f.1]
    exact no
  have v : ExD D A R (valores A R U) := ⟨U,g,h,rfl⟩
  intro i hi
  have t := List.all_eq_true.mp a i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,beq_iff_eq] at t
  have b := p (campo c i) _ v
  rw [t.1] at b
  rw [← t.2]
  exact unico b

open Lean Elab Term
elab "usePrivate% " mod:ident decl:ident : term => do
  let name := mkPrivateNameCore mod.getId decl.getId
  let info ← getConstInfo name
  return mkConst info.name

#print axioms acceptD
#print axioms concludeD
#print axioms profilesD
end Audit592.Cost
