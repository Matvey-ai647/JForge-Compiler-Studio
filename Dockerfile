FROM eclipse-temurin:21-jdk
WORKDIR /app

COPY . .
RUN javac -encoding UTF-8 compiler.java

CMD ["java", "compiler"]
