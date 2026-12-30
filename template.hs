import Data.Maybe

data Expr = Number Int |
            Boolean Bool |
            Id String  |
            Prim String |
            Cond Expr Expr Expr |
            App Expr Expr |
            Fun String Expr
          deriving (Eq, Show)

data Type = TInt |
            TBool |
            TFun Type Type |
            TVar String |
            TErr 
          deriving (Eq, Show)

showT :: Type -> String
showT TInt  
  = "Int"
showT TBool 
  = "Bool"
showT (TFun t t') 
  = "(" ++ showT t ++ " -> " ++ showT t' ++ ")"
showT (TVar a) 
  = a
showT TErr  
  = "Type error"

type TypeTable = [(String, Type)]

type TEnv 
  = TypeTable    -- i.e. [(String, Type)]

type Sub 
  = TypeTable    -- i.e. [(String, Type)]  

-- Built-in function types...
primTypes :: TypeTable
primTypes 
  = [("+", TFun TInt (TFun TInt TInt)),
     (">", TFun TInt (TFun TInt TBool)),
     ("==", TFun TInt (TFun TInt TBool)),
     ("not", TFun TBool TBool)]

------------------------------------------------------
-- PART I

-- Pre: The search item is in the table
lookUp :: Eq a => a -> [(a, b)] -> b
lookUp key  = fromJust . (lookup key)

tryToLookUp :: Eq a => a -> b -> [(a, b)] -> b
tryToLookUp key def pairs = fromMaybe def (lookup key pairs)

-- Pre: The given value is in the table
reverseLookUp :: Eq b => b -> [(a, b)] -> [a]
reverseLookUp val pairs = [key | (key, val') <- pairs, val == val']
--reverseLookUp val = concatMap (\(key, val') -> if val == val' then [key] else [])

occurs :: String -> Type -> Bool
occurs varId (TVar varId') = varId == varId'
occurs varId (TFun t1 t2) = occurs varId t1 || occurs varId t2
occurs _ _ = False

------------------------------------------------------
-- PART II

-- Pre: There are no user-defined functions (constructor Fun)
-- Pre: All variables in the expression have a binding in the given 
--      type environment
inferType :: Expr -> TEnv -> Type
inferType (Number _) _ = TInt
inferType (Boolean _) _ = TBool
inferType (Id varId) env = tryToLookUp varId TErr env
inferType (Prim primId) _ = tryToLookUp primId TErr primTypes
inferType (Cond e1 e2 e3) env =
    if type1 == TBool && type2 == type3
        then type1
        else TErr
    where
        type1 = inferType e1 env
        type2 = inferType e2 env
        type3 = inferType e3 env

inferType (App e1 e2) env = inferApp type1 type2
    where
        type1 = inferType e1 env
        type2 = inferType e2 env
        inferApp :: Type -> Type -> Type
        inferApp (TFun t1 t2) t
            | t == t1 = t2
            | otherwise = TErr
        inferApp _ _ = TErr

------------------------------------------------------
-- PART III

applySub :: Sub -> Type -> Type
--id variable name shadows preludes id so use a better name like v
applySub s (TVar id) = tryToLookUp id (TVar id) s
applySub s (TFun type1 type2) = TFun (applySub s type1) (applySub s type2)
applySub _ TInt = TInt
applySub _ TBool = TBool
applySub _ TErr = TErr

unify :: Type -> Type -> Maybe Sub
unify t t'
  = unifyPairs [(t, t')] []

unifyPairs :: [(Type, Type)] -> Sub -> Maybe Sub
unifyPairs [] sub = Just sub
unifyPairs ((TInt, TInt) : pairs) sub = unifyPairs pairs sub
unifyPairs ((TBool, TBool) : pairs) sub = unifyPairs pairs sub
unifyPairs ((TVar v, TVar v') : pairs) sub
    | v == v' = unifyPairs pairs sub

-- What were you doing crazy code repetition???
unifyPairs ((TVar v, t) : pairs) sub =
    if occurs v t
        then Nothing
        else unifyPairs newPairs newSub
            where
                newSub = (v, t) : sub
                newPairs = map ((\f (fst, snd) -> (f fst, f snd)) (applySub [(v, t)])) pairs

unifyPairs ((t, TVar v) : pairs) sub =
    if occurs v t
        then Nothing
        else unifyPairs newPairs newSub
            where
                newSub = (v, t) : sub
                newPairs = map ((\f (fst, snd) -> (f fst, f snd)) (applySub [(v, t)])) pairs
                -- Could maybe clean this lambda with a helper too and fst and snd
                -- May not be great variable names as kind of shadows prelude functions

unifyPairs ((TFun t1 t2, TFun t1' t2') : pairs) sub = unifyPairs newPairs sub
    where newPairs = (t1, t1') : (t2, t2') : pairs

unifyPairs _ _ = Nothing

------------------------------------------------------
-- PART IV

updateTEnv :: TEnv -> Sub -> TEnv
updateTEnv tenv tsub
  = map modify tenv
  where
    modify (v, t) = (v, applySub tsub t)

combine :: Sub -> Sub -> Sub
combine sNew sOld
  = sNew ++ updateTEnv sOld sNew

-- In combineSubs [s1, s2,..., sn], s1 should be the *most recent* substitution
-- and will be applied *last*
combineSubs :: [Sub] -> Sub
combineSubs 
  = foldr1 combine

inferPolyType :: Expr -> Type
inferPolyType
  = undefined

-- You may optionally wish to use one of the following helper function declarations
-- as suggested in the specification. 

-- inferPolyType' :: Expr -> TEnv -> [String] -> (Sub, Type, [String])
-- inferPolyType'
--   = undefined

-- inferPolyType' :: Expr -> TEnv -> Int -> (Sub, Type, Int)
-- inferPolyType' 
--   = undefined

------------------------------------------------------
-- Monomorphic type inference test cases from Table 1...

env :: TEnv
env = [("x",TInt),("y",TInt),("b",TBool),("c",TBool)]

ex1, ex2, ex3, ex4, ex5, ex6, ex7, ex8 :: Expr
type1, type2, type3, type4, type5, type6, type7, type8 :: Type

ex1 = Number 9
type1 = TInt

ex2 = Boolean False
type2 = TBool

ex3 = Prim "not"
type3 =  TFun TBool TBool

ex4 = App (Prim "not") (Boolean True)
type4 = TBool

ex5 = App (Prim ">") (Number 0)
type5 = TFun TInt TBool

ex6 = App (App (Prim "+") (Boolean True)) (Number 5)
type6 = TErr

ex7 = Cond (Boolean True) (Boolean False) (Id "c")
type7 = TBool

ex8 = Cond (App (Prim "==") (Number 4)) (Id "b") (Id "c")
type8 = TErr

------------------------------------------------------
-- Unification test cases from Table 2...

u1a, u1b, u2a, u2b, u3a, u3b, u4a, u4b, u5a, u5b, u6a, u6b :: Type
sub1, sub2, sub3, sub4, sub5, sub6 :: Maybe Sub

u1a = TFun (TVar "a") TInt
u1b = TVar "b"
sub1 = Just [("b",TFun (TVar "a") TInt)]

u2a = TFun TBool TBool
u2b = TFun TBool TBool
sub2 = Just []

u3a = TFun (TVar "a") TInt
u3b = TFun TBool TInt
sub3 = Just [("a",TBool)]

u4a = TBool
u4b = TFun TInt TBool
sub4 = Nothing

u5a = TFun (TVar "a") TInt
u5b = TFun TBool (TVar "b")
sub5 = Just [("b",TInt),("a",TBool)]

u6a = TFun (TVar "a") (TVar "a")
u6b = TVar "a"
sub6 = Nothing

------------------------------------------------------
-- Polymorphic type inference test cases from Table 3...

ex9, ex10, ex11, ex12, ex13, ex14 :: Expr
type9, type10, type11, type12, type13, type14 :: Type

ex9 = Fun "x" (Boolean True)
type9 = TFun (TVar "a1") TBool

ex10 = Fun "x" (Id "x")
type10 = TFun (TVar "a1") (TVar "a1")

ex11 = Fun "x" (App (Prim "not") (Id "x"))
type11 = TFun TBool TBool

ex12 = Fun "x" (Fun "y" (App (Id "y") (Id "x")))
type12 = TFun (TVar "a1") (TFun (TFun (TVar "a1") (TVar "a3")) (TVar "a3"))

ex13 = Fun "x" (Fun "y" (App (App (Id "y") (Id "x")) (Number 7)))
type13 = TFun (TVar "a1") (TFun (TFun (TVar "a1") (TFun TInt (TVar "a3"))) 
              (TVar "a3"))

ex14 = Fun "x" (Fun "y" (App (Id "x") (Prim "+"))) 
type14 = TFun (TFun (TFun TInt (TFun TInt TInt)) (TVar "a3")) 
              (TFun (TVar "a2") (TVar "a3"))

