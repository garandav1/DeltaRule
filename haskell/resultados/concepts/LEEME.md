# Resultados del artículo CONCEPTS

Proyección de Stem(K) a L' (mitad de los atributos) con `retraccionImp`, seguida de `Canonica.canonica`, frente a NextClosure sobre K|L'. Programa: `bench/ExpCanonica.hs`.

    ghc -O2 -isrc -outputdir build -o build/expcanonica bench/ExpCanonica.hs
    build/expcanonica real datos/F.ctx 20 1           # lenses, zoo, titanic, heart21
    build/expcanonica aleatorio 16 16 d s 10          # d = 0.2..0.8, s = 1..5
    build/expcanonica replicado G 16 d s 10           # G = 100, 1000, 10000; d = 0.3, 0.5; s = 1..3

`todo.csv`: una fila por proyección (730); `resumen.csv`: medianas por grupo. En las 730 la base canónica obtenida es igual a Stem(K|L').
