# Experimentos de la v3 (17-12-2026)

Programas nuevos para la librería Haskell v2.2 (van en `v2.2/bench/`):

- `ExpAleatorio.hs`: 9 densidades × 10 semillas, contextos aleatorios 16×16. Compara V1, V2 y Opt (V1 y V2 con un límite de 30 s), recalcula Stem(K|L') con NextClosure en cada paso y comprueba la equivalencia con el resultado de Opt.
- `ExpReales.hs`: Stem(K) de un contexto real; 20 subconjuntos L' aleatorios, cada uno con la mitad de los atributos. Compara la retracción (Opt, orden de menor coste) con NextClosure sobre K|L' y comprueba la equivalencia.

Compilación (desde v2.2):

    ghc -O2 -isrc -outputdir build -o build/expaleatorio bench/ExpAleatorio.hs
    ghc -O2 -isrc -outputdir build -o build/expreales bench/ExpReales.hs

Ejecución:

    for s in 1..10, i in 1..9:  ./build/expaleatorio i s 30 > res/a_i_s.csv
    ./build/expreales datos/zoo.ctx 20 1

Datos: `zoo`, `lenses`, `titanic` y `heart_disease` salen de los ficheros `.tab` de Orange 3.38.1 (wheel de PyPI) y se convierten con `datos/convertir_orange.py`. Los atributos multivaluados se escalan de forma nominal. En `heart21` solo se conservan las 21 columnas discretas: con 33 atributos, NextClosure no terminó en 10 minutos.

Máquina: VM Linux en la nube, 4 núcleos, GHC 9.4.7, 3 procesos a la vez. Los tiempos absolutos difieren de los de la sección 6.
